"""c1-untop-path (2026-12-11): a sampled version of tmp/top/stdgen.py, to reach standard matrices longer than std_b
(14 columns; the counterexample to C1UntopLinks has 18).  Breadth-first from SRO by the expansions n = 1..NMAX and
prefixes, keeping matrices above FLOOR with at most LMAX columns, as stdgen does; but each level of the frontier is cut
to a random sample of K matrices (seeded), because the full frontier grows about 1.45 times per level at LMAX = 18.
With a standard matrix START the search begins there instead of at SRO (its descendants only; START must be reached
from SRO by expansions, e.g. a matrix on the trace of a counterexample).  Every matrix is standard.
usage: nice -n 15 python3 gen_beam.py FLOOR LMAX NMAX K SEED OUT.pkl [START]"""
import sys, pickle, random
sys.path.insert(0, '/home/koteitan/proofs/trio/tools')
import trio

SRO = ((0, 0, 0), (1, 1, 1), (2, 1, 1), (3, 1, 0), (2, 0, 0))


def main():
    FLOOR = tuple(eval(sys.argv[1].replace(')(', '),(')))
    LMAX, NMAX, K, seed, out = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), sys.argv[6]
    rnd = random.Random(seed)
    start = tuple(eval(sys.argv[7].replace(')(', '),('))) if len(sys.argv) > 7 else SRO
    seen = {start}
    frontier = [start]
    level = 0
    while frontier:
        nxt = []
        for M in frontier:
            for n in range(1, NMAX + 1):
                N = tuple(map(tuple, trio.expand([list(c) for c in M], n)))
                for k in range(1, min(len(N), LMAX) + 1):
                    P = N[:k]
                    if P <= FLOOR or P in seen:
                        continue
                    seen.add(P)
                    nxt.append(P)
        if len(nxt) > K:
            nxt = rnd.sample(nxt, K)
        frontier = nxt
        level += 1
        print('level', level, 'frontier', len(frontier), 'seen', len(seen), file=sys.stderr, flush=True)
    data = sorted(seen - {SRO}) if start == SRO else sorted(seen)
    pickle.dump([list(m) for m in data], open(out, 'wb'))
    print('matrices', len(data), 'max length', max(len(m) for m in data))


if __name__ == '__main__':
    main()
