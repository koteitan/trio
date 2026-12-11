"""c1-arg-chain (2026-12-11): grafts of the frames where the field B_M < arg_T(b) is asked.  Start from the matrices
printed by probe_x1ttB2.py (the EX lines of a log); each round inserts one column (rows 0..max+1, 0..3, 0..1) at every
position, keeps the candidates where the premise of the field holds (probe_x1ttB2.measure counts a frame) and that
are standard (bms -s), and counts whether the field holds.  The kept matrices are the next round.
usage: nice -n 15 python3 graft_ttB.py LOG ROUNDS [NPROC [OUT.pkl]]"""
import sys, subprocess, collections, os, pickle
from multiprocessing import Pool
from probe_x1ttB2 import measure, mstr

BMS = os.path.expanduser('~/code/yaBMS/c/bms')


def std(M):
    return subprocess.run([BMS, '-s', mstr(M)], capture_output=True, text=True).stdout.strip() == '1'


def grow(M):
    out = []
    mx = max(c[0] for c in M) + 1
    for p in range(1, len(M) + 1):
        for a in range(0, mx + 1):
            for b in range(0, 4):
                for c in range(0, 2):
                    N = M[:p] + [(a, b, c)] + M[p:]
                    cnt, ex = measure(N)
                    if cnt and std(N):
                        out.append((tuple(N), cnt))
    return out


if __name__ == '__main__':
    log, rounds = sys.argv[1], int(sys.argv[2]); npr = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    front = []
    for line in open(log):
        if line.startswith('EX'):
            s = line.split("'")[1]
            front.append(tuple(eval(s.replace(')(', '),('))))
    seen = set(front)
    print('start', len(front), flush=True)
    tot = collections.Counter(); fails = []; allm = []
    for rd in range(rounds):
        nxt = []
        with Pool(npr) as pool:
            for res in pool.imap_unordered(grow, [list(m) for m in front]):
                for N, cnt in res:
                    if N in seen: continue
                    seen.add(N); nxt.append(N); tot.update(cnt)
                    if any('B < arg_T False' in k for k in cnt): fails.append(mstr(N))
        print('round', rd + 1, 'new', len(nxt), 'max length', max((len(m) for m in nxt), default=0), flush=True)
        front = nxt
        print('round', rd + 1, 'fails so far', len(fails), flush=True)
        allm.extend(nxt)
    for kk, v in sorted(tot.items()): print(v, kk)
    print('fails', len(fails))
    if len(sys.argv) > 4: pickle.dump([list(m) for m in allm], open(sys.argv[4], 'wb'))
    for f in fails[:5]: print('FAIL', f)
