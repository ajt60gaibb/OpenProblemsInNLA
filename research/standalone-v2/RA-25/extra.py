# Nima Sahraneshinsamani
"""Two chains from vertex 0, either merged or disjoint. Width per direction is 128."""
import numpy as np,csv
rng=np.random.default_rng(2517)
def trial(k,merge):
 # Two length-k paths from 0 to vertices k and 2k, then one final edge per terminal.
 J=[[] for _ in range(2*k+3)]
 J[0]=[1,k+1]
 for start in [0,k]:
  for j in range(1,k):
   J[start+j]=[k if merge and start and j==k-1 else start+j+1]
 J[k]=[2*k+1]
 if not merge:J[2*k]=[2*k+2]
 g=rng.normal(size=(len(J),128))
 # Unit off-mask input at {0,2k+1}. Its opposite injection is at a sink.
 Y=np.zeros_like(g);Y[0]=g[2*k+1];Y[2*k+1]=g[0]
 D={};B={}
 # When merged, visit the second branch before k.
 for i in [0,*range(1,k),*range(k+1,2*k+1),k]:
  if not J[i]:continue
  a=g[J[i]].T
  b=np.linalg.lstsq(a,Y[i],rcond=None)[0]
  dual=np.linalg.solve(a.T@a,a.T)
  for j,x,d in zip(J[i],b,dual):
   Y[j]-=x*g[i];D[i,j]=d;B[i,j]=x
 path=[]
 for start in [0,k]:
  v=[0,*range(start+1,start+k),k if merge else start+k,2*k+1 if merge or not start else 2*k+2]
  path.append(np.prod([D[i,j]@g[h] for h,i,j in zip([2*k+1]+v,v,v[1:])]))
 direct=[B[k,2*k+1]] if merge else [B[k,2*k+1],B[2*k,2*k+2]]
 predicted=[sum(path)] if merge else path
 assert np.allclose(predicted,direct,rtol=1e-8,atol=1e-17)
 return np.linalg.norm(direct),*path
with open('data/chains.csv','w') as f:
 w=csv.writer(f);w.writerow(['depth','merged','rep','terminal_norm','path1','path2'])
 for k in (2,4,6,8):
  for m in (0,1):
   for j in range(256):w.writerow([k,m,j,*trial(k,m)])
g=np.ones(4);h=np.array([1.,1.,0.,0.]);b=(g@h)/(g@g)
assert b==.5 and g@(h-b*g)==0
