"""Select bases for graft_c2.py among C2 matrices:
  bases_rw.json : the frame of c0 at r rewrites in M
  bases_hi.json : it rewrites and the high parts of the arguments of o_M(c0), o_N(c0) (N = M[2]) differ (the
                  instances of C2LastRwHi)
  bases_lc.json : r has a counted child before c0 (Lc0 != [])
each sorted by length.  usage: nice -n 15 python3 sel_bases.py <in.json> [<in.json> ...]   (writes into the cwd)"""
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import probe_c2res as PR
from probe_c2res import A, Z, lt, spa, sumN, split, succ, trio
rows = []; seen = set()
for f in sys.argv[1:]:
    for m in json.load(open(f)):
        if isinstance(m, dict): m = m.get('M') or m.get('matrix')
        m = [tuple(c) for c in m]
        if tuple(m) not in seen: seen.add(tuple(m)); rows.append(m)
rw = []; hi = []; lc = []
for M in rows:
    fr = PR.c2(M)
    if fr is None: continue
    C, r, q, Lc0, c0 = fr
    V = C.v(r); B = spa(V, sumN([C.o(d) for d in Lc0])); s, y, _ = C.o(c0)
    if Lc0: lc.append(M)
    if lt(B, y) and lt((V, Z, Z), (s, y, Z)):
        rw.append(M)
        N = [tuple(c) for c in trio.expand([list(c) for c in M], 2)]; CN = A.ctx(N)
        s2, y2, _ = CN.o(c0)
        if split(y2, (succ(s), Z, Z))[0] != split(y, (succ(s), Z, Z))[0]: hi.append(M)
for name, l in (('rw', rw), ('hi', hi), ('lc', lc)):
    l.sort(key=len); json.dump([[list(c) for c in M] for M in l], open('bases_%s.json' % name, 'w'))
    print(name, len(l), 'lengths', (len(l[0]), len(l[-1])) if l else None)
