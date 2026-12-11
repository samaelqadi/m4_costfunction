"""Host/Jetson microbenchmark; no performance claim until run on target hardware."""
import argparse,time,tracemalloc,json,statistics
from m4_costfunction import CostFunction,DafnyKernel,PythonKernel
from test_costfunction import edge,snapshot,delta
p=argparse.ArgumentParser();p.add_argument('--backend',choices=['python','dafny'],default='dafny');p.add_argument('--edges',type=int,default=1000);p.add_argument('--updates',type=int,default=100);a=p.parse_args()
if a.edges<1 or a.updates<1: p.error('positive edges and updates required')
s=CostFunction(kernel=DafnyKernel() if a.backend=='dafny' else PythonKernel());s.select_graph('mission-1');tracemalloc.start();t=time.perf_counter();r=s.process(snapshot(edges=[edge(i,L=1+i/100,H=1+i/100) for i in range(a.edges)]));initial=time.perf_counter()-t
assert r['status']=='APPLY' and not r['unpriceable'];times=[];hits=0
for v in range(2,a.updates+2):
    i=v%a.edges;t=time.perf_counter();r=s.process(delta(v,v-1,updated=[edge(i,L=1+i/100,H=1+i/100)]));times.append(time.perf_counter()-t);assert r['status']=='APPLY';hits+=r['cache_hits']
_,peak=tracemalloc.get_traced_memory();print(json.dumps({'backend':s.kernel.name,'initial_edges':a.edges,'initial_ms':initial*1000,'initial_edges_per_s':a.edges/initial,'update_median_ms':statistics.median(times)*1000,'update_max_ms':max(times)*1000,'cache_hit_rate':hits/a.updates,'traced_python_peak_bytes':peak,'note':'Synthetic flat crawl workload; tracemalloc adds overhead, does not measure total RSS or flight workloads.'},indent=2))
