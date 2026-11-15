"""C2 matrices among the prefixes of the expansions M[2], M[3] of C2 matrices (prefixes of standard matrices are
standard).  usage: nice -n 15 python3 prefix_c2.py <cap> <maxlen> <out.json> <in.json> [<in.json> ...]"""
import sys, os, json, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import probe_c2res as PR
from probe_c2res import trio
def work(args):
    M, maxlen = args
    out = []; cnt = collections.Counter()
    if PR.c2(M) is None: return cnt, out
    cnt['bases'] += 1
    for n in (2, 3):
        N = [tuple(c) for c in trio.expand([list(c) for c in M], n)]
        for k in range(len(M) + 1, min(len(N), maxlen) + 1):
            P = N[:k]
            if P[-1][2] != 1: continue
            cnt['prefixes with a last column of type t = 2'] += 1
            try:
                if PR.c2(P) is not None: out.append(P); cnt['C2 prefixes'] += 1
            except Exception:
                cnt['exception'] += 1
    return cnt, out
if __name__ == '__main__':
    from multiprocessing import Pool
    cap = int(sys.argv[1]); maxlen = int(sys.argv[2]); outf = sys.argv[3]
    rows = []; seen = set()
    for f in sys.argv[4:]:
        for m in json.load(open(f)):
            if isinstance(m, dict): m = m.get('M') or m.get('matrix')
            m = [tuple(c) for c in m]
            if tuple(m) not in seen: seen.add(tuple(m)); rows.append(m)
    rows.sort(key=len); rows = rows[:cap]
    tot = collections.Counter(); res = []; got = set(seen)
    with Pool(2) as pool:
        for cnt, out in pool.imap_unordered(work, [(M, maxlen) for M in rows], chunksize=10):
            tot.update(cnt)
            for P in out:
                if tuple(P) not in got: got.add(tuple(P)); res.append(P)
    res.sort(key=len)
    json.dump([[list(c) for c in P] for P in res], open(outf, 'w'))
    for k, v in sorted(tot.items()): print(v, k)
    print(len(res), 'new C2 matrices; lengths', (len(res[0]), len(res[-1])) if res else None)
