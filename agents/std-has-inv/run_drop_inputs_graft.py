"""Run drop-keeps-inv/probe_inputs.py (the five inputs of the drop lemma, Lean forms) on a .pkl list of matrices.
usage: nice -n 15 python3 run_drop_inputs_graft.py FAMILY.pkl [NPROC]"""
import sys, pickle, collections
sys.path.insert(0, '/home/koteitan/proofs/trio/agents/std-has-inv/drop-keeps-inv')
import probe_inputs as P
from multiprocessing import Pool
if __name__ == '__main__':
    data = pickle.load(open(sys.argv[1], 'rb'))
    tot = collections.Counter(); exs = {}
    with Pool(int(sys.argv[2]) if len(sys.argv) > 2 else 2) as pool:
        for c, e in pool.imap_unordered(P.work, [data[i:i + 50] for i in range(0, len(data), 50)]):
            tot.update(c)
            for k, v in e.items():
                if k not in exs or v[0] < exs[k][0]: exs[k] = v
    print('matrices', len(data))
    for k, v in sorted(tot.items()): print('%10d %s' % (v, k))
    for k, v in sorted(exs.items()): print('EX', k, v)
