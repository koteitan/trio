"""Column-level rightmost walk (2026-11-14). Calls ('o', i), ('v', i).
 o(i): CL(i) nonempty -> o(last counted child); else -> v(i).
 v(i): e1 = 0 -> stop 'zero'; e2 = 0: upg none -> stop 'succ1' (v = V+1); upg k -> v(k);
       e2 = 1: bump children of i: none -> stop 'omega1'; else j = last bump child, k = last child of j:
       children(j) empty -> stop 'omega-of-0'; else -> o(k).
Start at o(Rt) (Rt = last root). Does the walk visit a call of x (or stop at x's parent with t = 0)?"""
import sys, json, collections
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z
from pv2 import load
def walk(C, M, start):
    call = start; seen = []
    for _ in range(4 * len(M) + 10):
        seen.append(call)
        kind, i = call
        if kind == 'o':
            cl = C.CL(i)
            call = ('o', cl[-1]) if cl else ('v', i)
        else:
            if M[i][1] == 0: return seen, 'zero'
            if M[i][2] == 0:
                k = C.upg(i)
                if k is None: return seen, 'succ1'
                call = ('v', k)
            else:
                bb = C.e.bump(i)
                js = [j for j in C.ch(i) if M[j] == bb]
                if not js: return seen, 'omega1'
                ch = C.ch(js[-1])
                if not ch: return seen, 'omega-of-0'
                call = ('o', ch[-1])
    return seen, 'loop'
def measure(m):
    M = list(map(tuple, m)); cnt = collections.Counter(); ex = {}
    if not M < SRO: return cnt, ex
    x = len(M) - 1
    if x < 1 or M[x] == (0, 0, 0): return cnt, ex
    C = Ctx(M)
    if not C.ok: return cnt, ex
    t = 2 if M[x][2] else (1 if M[x][1] else 0)
    Rt = max(i for i in range(len(M)) if M[i] == (0, 0, 0))
    seen, stop = walk(C, M, ('o', Rt))
    hitx = any(i == x for _, i in seen)
    cnt['t%d hits x=%s stop=%s' % (t, hitx, stop)] += 1
    if not hitx and ('t%d' % t) not in ex:
        ex['t%d' % t] = (''.join('(%d,%d,%d)' % c for c in M), seen[-6:], stop)
    return cnt, ex
if __name__ == '__main__':
    from multiprocessing import Pool
    sets = json.load(open('/home/koteitan/proofs/trio/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    names = sys.argv[1:]
    sets = [f for f in sets if f.split('/')[-1] in names]
    tot = collections.Counter(); exs = {}
    with Pool(3) as pool:
        for f in sets:
            for c, e in pool.imap_unordered(measure, load(f), chunksize=200):
                tot.update(c)
                for k, v in e.items():
                    if k not in exs or len(v[0]) < len(exs[k][0]): exs[k] = v
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in exs.items(): print('EX', k, v)
