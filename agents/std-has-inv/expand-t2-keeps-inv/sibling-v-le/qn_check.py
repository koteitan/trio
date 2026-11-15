"""The statements of the basic interface (V3ASibKBasic) at the counterexamples of agent QN (2026-11-16).
The matrices are read from the Lean files of agent QN: Cex.N (33 columns, VSmallRAll and FrameClosed fail),
CexV.M (26 columns, T2VRAQNDom fails), CexF.M (25 columns, T2SeedQNDomF fails).
For each matrix K and for K[2], K[3] (when the last column is not zero):
  Good3 (all values in standard form, counted children not increasing), the other fields as measured by
  probe_inv3_prefix.inv_fields (reported, not required),
  SibColW: every pair of adjacent same-column siblings u < w has v(w) <= v(u), at the matrix and at every prefix,
  step monotonicity: v_N(i) <= v_K(i), o_N(i) <= o_K(i) for i < x,  and  root(N) < root(K)."""
from common import *
import re
LEAN = '/home/koteitan/proofs/trio/Ytosk/lean/Ytosk/'
def mats(fn):
    out = []
    for m in re.finditer(r'def (N|M) : Mat := \[(.*?)\]\n', open(LEAN + fn).read()):
        cols = re.findall(r'\((\d+), (\d+), (\d+)\)', m.group(2))
        out.append([tuple(map(int, c)) for c in cols])
    return out
def fields(C):
    bad = collections.Counter(); tot = collections.Counter()
    def note(f, ok, info=None):
        if ok is None: return
        tot[f] += 1
        if not ok: bad[f] += 1
    PP.inv_fields(C, note)
    return tot, bad
def sib(C, M):
    n = 0; viol = []
    for p in range(len(M)):
        ch = C.ch(p)
        for a, b in zip(ch, ch[1:]):
            if M[a] == M[b]:
                n += 1
                if not le(C.v(b), C.v(a)): viol.append((p, a, b))
    return n, viol
def report(name, M):
    C = Ctx(M)
    print('==', name, 'columns', len(M), 'evaluates', C.ok)
    if not C.ok: return None
    tot, bad = fields(C)
    print('   Good3 failures', bad['Good3'], 'of', tot['Good3'], '| other fields with failures:',
          {f: bad[f] for f in bad if f != 'Good3'})
    n, viol = sib(C, M)
    np = 0; vp = []
    for k in range(1, len(M)):
        Ck = Ctx(M[:k])
        if not Ck.ok: print('   prefix', k, 'does not evaluate'); continue
        a, b = sib(Ck, M[:k]); np += a; vp += [(k,) + t for t in b]
        tk, bk = fields(Ck)
        if bk['Good3']: print('   prefix', k, 'Good3 failures', bk['Good3'])
    print('   SibColW pairs', n, 'violations', viol, '| at the proper prefixes: pairs', np, 'violations', vp)
    return C
def main():
    L = [('Cex.N', mats('V3AQNCex.lean')[0])]
    q = mats('V3AQNCexQN.lean')
    L += [('CexV.M', q[0]), ('CexF.M', q[1])]
    for name, M in L:
        C = report(name, M)
        x = len(M) - 1
        if C is None or M[x] == (0, 0, 0): continue
        for n in (2, 3):
            N = [tuple(c) for c in trio.expand([list(c) for c in M], n)]
            CN = report('%s[%d]' % (name, n), N)
            if CN is None: continue
            okv = [i for i in range(x) if not le(CN.v(i), C.v(i))]
            oko = [i for i in range(x) if not le(CN.o(i), C.o(i))]
            strict = sum(1 for i in range(x) if CN.v(i) != C.v(i))
            print('   step monotonicity: v failures', okv, 'o failures', oko, '| v changed at', strict, 'of', x,
                  'columns | root(N) < root(K):', lt(CN.e.value(), C.e.value()))
if __name__ == "__main__": main()
