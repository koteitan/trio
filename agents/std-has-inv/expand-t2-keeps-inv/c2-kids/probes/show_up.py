import sys, json, collections
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv3_prefix import Ctx, Z, lt, le
import ytosk_eval as Y
def mstr(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)
rows = json.load(open('c2_frames.json'))
for row in rows:
    M = [tuple(c) for c in row['M']]; x, r, q = row['x'], row['r'], row['q']
    C = Ctx(M)
    if not C.ok: print('UNRES', mstr(M), x, r, q); continue
    cl = C.CL(r)
    if not cl: continue
    c0 = cl[-1]
    if C.upg(c0 - 1) == c0:
        print(mstr(M), 'x', x, 'r', r, 'q', q, 'c0', c0, 'CL r', cl, 'ch r', C.ch(r), 'ch c0', C.ch(c0), 'CL c0', C.CL(c0), 'upg', {i: C.upg(i) for i in range(len(M)) if C.upg(i) is not None})
