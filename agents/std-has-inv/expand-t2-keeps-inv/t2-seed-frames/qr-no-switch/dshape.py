"""The shape of the sibling d (the only element of L') in the open instances found by gen_qrd.py and collect_qrd.py:
rigid = the subtree of d is [d, d+1, d+2], d+1 the bump child of d, d+2 a leaf that upgrades to c = d+3.
Also: do all children of r have the column of x."""
import sys, json, glob, collections
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
import ytosk_eval2 as Y2
cnt = collections.Counter(); ex = {}
seen = set()
def mstr(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)
for f in sorted(glob.glob('qrd_*.json')) + sorted(glob.glob('gen_qrd_*.json')):
    for row in json.load(open(f)):
        M = [tuple(t) for t in (row[0] if isinstance(row[0][0], list) else row)]
        if tuple(M) in seen: continue
        seen.add(tuple(M))
        x = len(M) - 1
        e = Y2.Ev2(M); r = e.par(2, x)
        ch = e.children[r]
        # counted children: last is x, before it c, before it d
        c = ch[-2]; d = ch[-3] if len(ch) >= 3 else None
        if d is None: cnt['no d'] += 1; continue
        rigid = (c == d + 3 and e.children[d] == [d + 1] and M[d + 1] == e.bump(d)
                 and e.children[d + 1] == [d + 2] and e.children[d + 2] == [] and e._upg[d + 2] == c)
        k = 'd rigid: %s' % rigid
        cnt[k] += 1
        if k not in ex or len(M) < ex[k][0]: ex[k] = (len(M), mstr(M), (r, d, c))
        cnt['#children of r = %d' % len(ch)] += 1
        cnt['all children of r have the column of x: %s' % all(M[k] == M[x] for k in ch)] += 1
for k, v in sorted(cnt.items()): print(v, k)
for k, v in sorted(ex.items()): print('EX', k, v)
