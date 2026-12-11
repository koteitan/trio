"""c1-untop-path (2026-12-11): random expansion walks from SRO, to reach standard matrices longer than std_b (which
stops at 14 columns; the counterexample to C1UntopLinks has 18).  Each walk expands the current matrix by a random
n drawn with the weights W (default 0:1,1:2,2:2,3:2, i.e. n = 0 with probability 1/7); when the result is longer than MAXLEN it lowers n, and it
restarts from SRO when even n = 0 is too long.  Every matrix
reached is standard; all their prefixes are stored too (standard forms are closed under prefixes), without duplicates.
usage: nice -n 15 python3 gen_walk.py SEED WALKS STEPS MAXLEN OUT.pkl [W, e.g. 0:1,1:7,2:2]"""
import sys, random, pickle
sys.path.insert(0, '/home/koteitan/proofs/trio/tools')
from trio import expand

SRO = ((0, 0, 0), (1, 1, 1), (2, 1, 1), (3, 1, 0), (2, 0, 0))


def main():
    seed, walks, steps, maxlen, out = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
    w = sys.argv[6] if len(sys.argv) > 6 else '0:1,1:2,2:2,3:2'
    ns, ws = zip(*[(int(a), int(b)) for a, b in (t.split(':') for t in w.split(','))])
    rnd = random.Random(seed)
    seen = set()
    for _ in range(walks):
        X = SRO
        for _ in range(steps):
            n = rnd.choices(ns, ws)[0]
            while True:
                Y = tuple(tuple(c) for c in expand([list(c) for c in X], n))
                if len(Y) <= maxlen or n == 0:
                    break
                n -= 1
            if len(Y) > maxlen or len(Y) < 2:
                break
            X = Y
            for k in range(2, len(X) + 1):
                seen.add(X[:k])
    data = sorted(seen, key=lambda m: (len(m), m))
    pickle.dump([list(m) for m in data], open(out, 'wb'))
    print('matrices', len(data), 'max length', max(len(m) for m in data))


if __name__ == '__main__':
    main()
