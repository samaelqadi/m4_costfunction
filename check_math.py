"""Z3 counterexample queries for aggregate equations and update gate; not a proof of adapter code."""
from pathlib import Path
import re, ctypes as C, ctypes.util
from fractions import Fraction as Q
from m4_costfunction import WEIGHTS_TEXT,WEIGHT_INTS,SCALE
base=Path(__file__).parent/'provenance'/'M4_COSTFUNCTION_previous.dfy'
old=re.findall(r'(\d+\.\d+) \* f\.(\w+)',base.read_text().split('function Cost(f: Features): real {',1)[1].split('}',1)[0])
assert tuple(w for w,_ in old)==WEIGHTS_TEXT
src=Path(__file__).with_name('M4Kernel.dfy').read_text(); coefficients=tuple(int(w) for w in re.findall(r'(\d+)\*[a-i]\b',src.split('static function Weighted',1)[1].split('}',1)[0]))
assert coefficients==WEIGHT_INTS and all(Q(x,SCALE)==Q(y) for x,y in zip(coefficients,WEIGHTS_TEXT))
print('All nine original coefficients match both executable backends exactly.')
try:
    import z3
    def solve(q):
        s=z3.Solver();s.from_string(q);return str(s.check())
except ImportError:
    lib=C.CDLL(ctypes.util.find_library('z3') or 'libz3.so.4')
    lib.Z3_mk_config.restype=C.c_void_p;lib.Z3_mk_context.argtypes=[C.c_void_p];lib.Z3_mk_context.restype=C.c_void_p
    lib.Z3_del_config.argtypes=[C.c_void_p];lib.Z3_del_context.argtypes=[C.c_void_p]
    lib.Z3_eval_smtlib2_string.argtypes=[C.c_void_p,C.c_char_p];lib.Z3_eval_smtlib2_string.restype=C.c_char_p
    def solve(q):
        cfg=lib.Z3_mk_config();ctx=lib.Z3_mk_context(cfg);lib.Z3_del_config(cfg)
        try:return lib.Z3_eval_smtlib2_string(ctx,(q+'\n(check-sat)').encode()).decode().strip()
        finally:lib.Z3_del_context(ctx)
w=WEIGHTS_TEXT
pre='(set-logic QF_LIRA)\n'+''.join(f'(declare-const {x} Real)\n' for x in 'l l2 h h2 a a2 d d2 s s2 v t n'.split())+'''(declare-const last Int)(declare-const incoming Int)(declare-const parent Int)(declare-const same Bool)
(define-fun sh ((h Real)(v Real)) Real (ite (<= h (* 1.5 v)) h (* 1.5 v)))
'''+f'''(define-fun crawl ((l Real)(a Real)(d Real)) Real (+ (ite (>= l d) (- l d) 0) (* {w[1]} a) (* {w[2]} d)))
(define-fun air ((h Real)(a Real)(d Real)(s Real)(t Real)(n Real)) Real (+ (* {w[3]} (- h s)) (* {w[4]} a) (* {w[5]} d) (* {w[8]} s) (* {w[6]} t) (* {w[7]} n)))
(define-fun gate () Int (ite (< incoming last) 0 (ite (= incoming last) (ite same 1 2) (ite (= parent last) 3 4))))
'''
checks=[
 ('crawl_nonnegative','(and (>= l 0) (>= a 0) (>= d 0))','(>= (crawl l a d) 0)'),
 ('crawl_aggregation','(and (>= l d) (>= l2 d2) (>= d 0) (>= d2 0) (>= a 0) (>= a2 0))','(= (crawl (+ l l2) (+ a a2) (+ d d2)) (+ (crawl l a d) (crawl l2 a2 d2)))'),
 ('shared_range','(and (>= h 0) (>= v 0))','(and (>= (sh h v) 0) (<= (sh h v) h) (<= (sh h v) (* 1.5 v)))'),
 ('shared_monotone','(and (>= h 0) (>= h2 h) (>= v 0))','(and (<= (sh h v) (sh h2 v)) (<= (- h (sh h v)) (- h2 (sh h2 v))))'),
 ('air_nonnegative','(and (>= s 0) (>= h s) (>= a 0) (>= d 0) (>= t 0) (>= n 0))','(>= (air h a d s t n) 0)'),
 ('air_aggregation','true','(= (air (+ h h2) (+ a a2) (+ d d2) (+ s s2) t n) (+ (air h a d s t n) (air h2 a2 d2 s2 0 0)))'),
 ('air_enclosure','(and (<= s s2) (<= (- h s) (- h2 s2)))','(<= (air h a d s t n) (air h2 a d s2 t n))'),
 ('flat_crawl','(> l 0)','(< (crawl l 0 0) (air l 0 0 0 0 0))'),
 ('transition_once','true',f'(= (- (air h a d s 1 1) (air h a d s 0 0)) (+ {w[6]} {w[7]}))'),
 ('gate_stale','(< incoming last)','(= gate 0)'),
 ('gate_conflict','(and (= incoming last) (not same))','(= gate 2)'),
 ('gate_duplicate','(and (= incoming last) same)','(= gate 1)'),
 ('gate_next','(and (> incoming last) (= parent last))','(= gate 3)'),
 ('gate_gap','(and (> incoming last) (not (= parent last)))','(= gate 4)'),
 ('horizontal_order_rejects_oversized_component','(and (> l 0) (> h l))','(not (<= h l))'),
 ('relative_tolerance_rejects_100x','(and (> l 0) (= h (* 100 l)))','(> (- h l) (* 0.000000001 h))'),
 ('relative_tolerance_does_not_hide_nonzero','(> h 0)','(> h (* 0.000000001 h))'),
]
for name,assume,claim in checks:
    r=solve(pre+f'\n(assert {assume})\n(assert (not {claim}))');print(name,r);assert r=='unsat',r
print(f'{len(checks)}/{len(checks)} counterexample queries UNSAT')

# New rotation policy: an explicitly configured positive coefficient, not a
# learned coefficient. These exact-real properties do not prove the adapter.
rot_pre='''(set-logic QF_NRA)
(declare-const k Real)(declare-const a Real)(declare-const b Real)
(define-fun rot ((x Real)) Real (* k x))
'''
rot_checks=[
 ('rotation_positive','(and (> k 0) (> a 0))','(> (rot a) 0)'),
 ('rotation_monotone','(and (> k 0) (>= a 0) (> b a))','(> (rot b) (rot a))'),
 ('rotation_additive','(and (> k 0) (>= a 0) (>= b 0))','(= (rot (+ a b)) (+ (rot a) (rot b)))'),
]
for name,assume,claim in rot_checks:
    r=solve(rot_pre+f'\n(assert {assume})\n(assert (not {claim}))');print(name,r);assert r=='unsat',r
print(f'{len(checks)+len(rot_checks)}/{len(checks)+len(rot_checks)} total counterexample queries UNSAT')
