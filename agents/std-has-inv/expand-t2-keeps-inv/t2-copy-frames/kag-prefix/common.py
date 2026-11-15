"""The shared helpers live in ../v-dom/common.py."""
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'v-dom'))
import importlib.util
_spec = importlib.util.spec_from_file_location(
    'vdom_common', os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'v-dom', 'common.py'))
_m = importlib.util.module_from_spec(_spec); _spec.loader.exec_module(_m)
globals().update({k: v for k, v in vars(_m).items() if not k.startswith('__')})
