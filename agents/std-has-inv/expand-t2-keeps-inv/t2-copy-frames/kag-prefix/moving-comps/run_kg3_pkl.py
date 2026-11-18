"""Run probe_kg3.measure on one pickle of matrices (2026-11-19), e.g. tmp/claude/ext1x_t2.pkl, expP_t2_C.pkl,
tmp/inv/graft_family.pkl. KG3 is a hypothesis of the top theorems translation_order_res38 / translation_surj_res48.
usage: nice -n 15 python3 run_kg3_pkl.py FAMILY.pkl [NPROC]"""
import os, sys, pickle, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import probe_kg3 as K
from multiprocessing import Pool
if __name__ == '__main__':
    data = pickle.load(open(sys.argv[1], 'rb'))
    tot = collections.Counter(); exs = {}
    with Pool(int(sys.argv[2]) if len(sys.argv) > 2 else 2) as pool:
        for c, e in pool.imap_unordered(K.measure, data, chunksize=50):
            tot.update(c)
            for k, v in e.items():
                if k not in exs or v[0] < exs[k][0]: exs[k] = v
    print('matrices', len(data))
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()): print('EX', k, v)
