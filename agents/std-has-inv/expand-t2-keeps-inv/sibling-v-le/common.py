"""Common imports for the sibling-v-le probes (evaluator, set loader, term helpers)."""
import sys, json, collections, os
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/ytosk-handoff/probes/t2-1016b',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, ONE, lt, le, sumN, comps, isOT, summ, last
import probe_inv3_prefix as PP
import ytosk_eval as Y
import trio
from pv2 import load
SETS = json.load(open('/home/koteitan/proofs/trio/tmp/codex/inv3v3_inputs_sets_20261101.json'))
BIG = {'std_b', 'expPt2', 'ext2n2', 'ext2', 't2ext', 'graftA3', 'graftQ3'}
def setname(f): return f.split('/')[-1].replace('.pkl', '')
def small_sets(): return [f for f in SETS if setname(f) not in BIG]
def mstr(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)
def subt(M, i):
    out = [i]
    for k in range(i + 1, len(M)):
        if M[k][0] > M[i][0]: out.append(k)
        else: break
    return out
def ts(t):
    """Readable term: psi_a(b)+c as p[a](b)+..., naturals as numbers, w for omega."""
    if not t: return '0'
    parts = []; n = 0
    while t:
        a, b, c = t
        if not a and not b: n += 1
        else:
            if n: parts.append(str(n)); n = 0
            if not b and a == ONE: parts.append('W1')
            elif not b: parts.append('W{%s}' % ts(a))
            elif not a: parts.append('w^(%s)' % ts(b)) if b != ONE else parts.append('w')
            else: parts.append('p[%s](%s)' % (ts(a), ts(b)))
        t = c
    if n: parts.append(str(n))
    return '+'.join(parts)
def pairs3(C, M):
    """The SibColU3 instances (p, u, w) of M."""
    for p in range(len(M)):
        ch = C.ch(p)
        for u, w in zip(ch, ch[1:]):
            if M[u] != M[w] or M[u] == C.e.bump(p): continue
            if C.counted(p, u) and C.counted(p, w): continue
            bb = C.e.bump(w)
            jw = [j for j in C.ch(w) if M[j] == bb]
            if not jw or all(not C.ch(j) for j in jw): continue
            yield p, u, w
def E(C, i): return sumN([ONE] + [C.bumpTerm(i, j) for j in C.ch(i)])
