"""On the collected open instances of QRNoSwitchD (qrd_*.json): the consumer's inequality X <= B
(X = step V B' (o_T c), B = step V B' (o_M c)), whether T triggers, and whether o_T(c) = o_M(c)."""
import sys, json, glob, collections
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv3_prefix import Ctx, Z, lt, le, sumN, spa, step
seen = {}
for f in sorted(glob.glob('qrd_*.json')):
    for M, r, c in json.load(open(f)): seen[json.dumps(M)] = (r, c)
cnt = collections.Counter()
for k, (r, c) in seen.items():
    M = [tuple(t) for t in json.loads(k)]; x = len(M) - 1
    C = Ctx(M); T = Ctx(M[:-1])
    if not (C.ok and T.ok): cnt['unresolved'] += 1; continue
    cl = C.CL(r); a = C.v(r)
    Bp = spa(a, sumN([C.o(d) for d in cl[:-2]]))
    s, y, _ = C.o(c); s2, y2, _ = T.o(c)
    B = step(a, Bp, s, y); X = step(a, Bp, s2, y2)
    trigT = lt(Bp, y2) and lt((a, Z, Z), (s2, y2, Z))
    cnt['instances'] += 1
    cnt['X<=B: %s' % le(X, B)] += 1
    cnt['T triggers: %s' % trigT] += 1
    cnt['oT(c)=oM(c): %s' % (T.o(c) == C.o(c))] += 1
    cnt['len(L\')=%d' % (len(cl) - 2)] += 1
for k, v in sorted(cnt.items()): print(v, k)
