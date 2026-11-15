"""print the qn data of given matrices: python3 qnshow.py '(0,0,0)(1,1,1)...' ...  (or SET=name N=10 for the smallest qn frames with Lc != [] of a set)"""
import sys, os, re
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from qn5 import *
def parse(s): return [tuple(int(v) for v in t.split(',')) for t in re.findall(r'\(([^)]*)\)', s)]
def show(M):
    x = len(M) - 1
    r = par(M, 2, x); q = par(M, 0, x)
    C = Ctx(M)
    print(mstr(M), 'ok' if C.ok else 'EVAL FAIL', 'r=%s q=%s' % (r, q))
    if not C.ok or r is None or q is None: return
    clM = C.CL(r)
    print('  CL(r) =', clM, ' children(q) =', C.ch(q), ' CL(q) =', C.CL(q))
    V = C.v(r); vq = C.v(q)
    W0 = sumN([ONE] + [C.bumpTerm(q, d) for d in C.ch(q) if d < x])
    S = Y.add(V, Y.omega(W0))
    Lc = clM[:-1] if clM and clM[-1] == q else None
    print('  V =', Y.tstr(V), ' v(q) =', Y.tstr(vq), " s' =", Y.tstr(S))
    if Lc is None: print('  not qn'); return
    B = spa(V, sumN([C.o(d) for d in Lc]))
    print('  Lc =', Lc, ' o(Lc) =', [Y.tstr(C.o(d)) for d in Lc], ' B =', Y.tstr(B))
    print('  o(r) =', Y.tstr(C.o(r)))
    fM, pM = frames(C)
    print('  path levels of r:', [Y.tstr(u) for u in pM[r]])
    for i in range(len(M)):
        print('    %2d %s  v=%s  o=%s' % (i, M[i], Y.tstr(C.v(i)), Y.tstr(C.o(i))))
if __name__ == '__main__':
    if os.environ.get('SET'):
        sets = json.load(open('/home/koteitan/proofs/trio/tmp/codex/inv3v3_inputs_sets_20261101.json'))
        f = [f for f in sets if f.split('/')[-1][:-4] == os.environ['SET']][0]
        out = []
        for m in load(f):
            M = [tuple(c) for c in m]; x = len(M) - 1
            if x < 1 or M[x][2] == 0 or not M < SRO: continue
            r = par(M, 2, x); q = par(M, 0, x)
            if r is None or q is None or q == r: continue
            C = Ctx(M)
            if not C.ok: continue
            cl = C.CL(r)
            if cl and cl[-1] == q and len(cl) > 1: out.append(M)
        out.sort(key=len)
        for M in out[:int(os.environ.get('N', '5'))]: show(M)
    for s in sys.argv[1:]: show(parse(s))
