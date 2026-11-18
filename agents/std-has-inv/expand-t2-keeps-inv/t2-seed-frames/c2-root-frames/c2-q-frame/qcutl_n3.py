"""probe_qcutl.measure with nmax = 3, as a one-argument entry point for std-has-inv/probe_others_graft.py (2026-11-19)."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import probe_qcutl as Q
def measure(M): return Q.measure(M, 3)
