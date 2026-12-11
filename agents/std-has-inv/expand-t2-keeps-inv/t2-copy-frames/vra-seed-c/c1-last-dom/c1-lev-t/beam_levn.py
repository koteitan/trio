"""c1-lev-t (2026-12-11): a beam of standard matrices grown column by column from a standard START (standard matrices are
closed under prefixes, so every standard extension is reached), each candidate checked with `bms -s` of yaBMS (row 2
at most 1); every standard matrix of the beam is measured with probe_levn.measure (levels of r in M, M[n], M.take x,
and the condition C1DomAt / QVRAt at them).  Per level K random matrices are kept (seeded).
usage: nice -n 15 python3 beam_levn.py START LMAX K SEED BMS_BINARY"""
import sys, random, subprocess, collections
sys.argv_saved = list(sys.argv); sys.argv = sys.argv[:1]
import probe_levn as P
sys.argv = sys.argv_saved


def mstr(M):
    return ''.join('(%d,%d,%d)' % c for c in M)


def is_std(bms, M):
    out = subprocess.run([bms, '-s', mstr(M)], capture_output=True, text=True).stdout.strip()
    return out == '1'


def main():
    start = tuple(eval(sys.argv[1].replace(')(', '),(')))
    LMAX, K, seed, bms = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
    rnd = random.Random(seed)
    tot = collections.Counter(); exs = []
    frontier = [start]
    while frontier and len(frontier[0]) < LMAX:
        nxt = []
        for M in frontier:
            a0 = M[-1][0]
            for a in range(0, a0 + 2):
                for b in range(0, a + 1):
                    for c in range(0, min(b, 1) + 1):
                        N = M + ((a, b, c),)
                        if list(N) < P.SROT and is_std(bms, N):
                            nxt.append(N)
        for N in nxt:
            cnt, ex = P.measure(list(N))
            tot.update(cnt); exs.extend(ex)
        print('level', len(frontier[0]) + 1, 'standard', len(nxt), flush=True)
        rnd.shuffle(nxt)
        frontier = nxt[:K]
    for k, v in sorted(tot.items()): print(v, k)
    exs.sort()
    for e in exs[:30]: print('EX', e)


main()
