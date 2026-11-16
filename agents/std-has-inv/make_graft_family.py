"""Write the grafted family as a pickled list of matrices (for the probes that read .pkl sets with audit.load):
every line M of graft3_matrices.txt, M[2], M[3], and every prefix (length >= 2) of M[2]; duplicates removed.
usage: python3 make_graft_family.py graft3_matrices.txt OUT.pkl   (OUT under tmp/, .pkl files are not in git)"""
import sys, pickle
QN = '/home/koteitan/proofs/trio/agents/std-has-inv/expand-t2-keeps-inv/t2-seed-frames/qn-dom-f'
sys.path.insert(0, QN)
from cex_inv import trio, parse
seen = set(); out = []
for line in open(sys.argv[1]):
    if not line.strip(): continue
    M = [tuple(c) for c in parse(line.strip())]
    mats = [M] + [[tuple(c) for c in trio.expand([list(c) for c in M], k)] for k in (2, 3)]
    mats += [mats[1][:L] for L in range(2, len(mats[1]))]
    for P in mats:
        t = tuple(P)
        if len(t) >= 2 and t not in seen: seen.add(t); out.append(list(t))
pickle.dump(out, open(sys.argv[2], 'wb'))
print(len(out), 'matrices')
