"""Invariants of the chain engine for field 2 of C2Kids6, on the changed calls (b, i), r < i < q, of C2 frames
(N = M[n], n = 2, 3, against M):
  KK   : there is t <= q with upg(t-1) = t, i an ancestor-or-self of t-1, i not an ancestor of t,
         and t = q or v(t) changed;
  Vtop : a changed v is at a topped column, and sigma.v <= rho.v;
  Olast: a changed o(p) with unchanged v(p) has exactly one changed counted child, the last counted child;
  RO   : o_N(i) <= o_M(i);   SS : arg_N(i) != 0 -> same subscript and arg_N(i) <= arg_M(i).
usage: chain_inv.py file.json ... | chain_inv.py -m "<matrix>" ..."""
import sys, json, collections
from c2lib import *
cnt = collections.Counter(); ex = {}
def note(k, M, info=None):
    cnt[k] += 1
    if k not in ex or len(M) < ex[k][0]: ex[k] = (len(M), mstr(M), info)
def frames(args):
    if args and args[0] == '-m':
        for s in args[1:]: yield parse(s)
    else:
        for f in args:
            for row in json.load(open(f)): yield [tuple(c) for c in (row['M'] if isinstance(row, dict) else row)]
seen = set()
for M in frames(sys.argv[1:]):
    if tuple(M) in seen: continue
    seen.add(tuple(M))
    fr = c2frame(M)
    if fr is None: continue
    C = fr['C']; q = fr['q']; r = fr['r']
    cnt['C2 frames'] += 1
    for n in (2, 3):
        N = [tuple(c) for c in trio.expand([list(c) for c in M], n)]
        CN = Ctx(N)
        if not CN.ok: cnt['N unresolved'] += 1; continue
        chv = {i for i in range(r + 1, q + 1) if CN.v(i) != C.v(i)}
        cho = {i for i in range(r + 1, q) if CN.o(i) != C.o(i)}
        TG = {t for t in range(r + 2, q + 1) if C.upg(t - 1) == t and (t == q or t in chv)}
        def KK(i): return any(anc0(C, i, t - 1) and not anc0(C, i, t) for t in TG)
        for i in sorted(cho | {i for i in chv if i < q}):
            note('KK: %s' % KK(i), M, (n, r, q, i))
        for i in chv:
            if i == q: continue
            note('Vtop: %s' % bool(C.e.topped(i)), M, (n, r, q, i))
            note('V mono: %s' % le(CN.v(i), C.v(i)), M, (n, r, q, i))
        for p in cho:
            note('RO: %s' % le(CN.o(p), C.o(p)), M, (n, r, q, p))
            sN, yN, _ = CN.o(p); sM, yM, _ = C.o(p)
            if yN != Z: note('SS: %s' % (sN == sM and le(yN, yM)), M, (n, r, q, p))
            if p in chv: continue
            cl = C.CL(p); ch = [c for c in cl if c in cho]
            note('Olast: %s' % (len(ch) == 1 and ch[0] == cl[-1]), M, (n, r, q, p, cl, ch))
        note('#detour targets: %d' % (len(TG) - 1), M, (n, r, q, sorted(TG)))
for k, v in sorted(cnt.items()): print(v, k)
for k, v in sorted(ex.items()):
    if 'False' in k or 'detour targets: 1' in k or 'detour targets: 2' in k: print('EX', k, v)
