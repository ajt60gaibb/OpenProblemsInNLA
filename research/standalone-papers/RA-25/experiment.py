# Nima Sahraneshinsamani
"""Uncapped layer and correction passes on a five-ary tree, s=1."""
import numpy as np
import csv
from checks.reuse import order
rng=np.random.default_rng(2501)
def tree():
 M=np.zeros((26,130),bool)
 M[0,:5]=True
 for i in range(25):
  M[i+1,i//5]=True
  M[i+1,5+i*5:10+i*5]=True
 return M
mask=tree()
m,n=mask.shape
plan=order(mask)
assert max(len(J) for i,J in plan)==1 and mask.sum()==155
# Each outgoing edge gets exactly one correction in the total order.
earlier,later=map(np.array,zip(*[(i,J[0]) for i,J in plan if J]))
I=np.minimum(earlier,later);J=np.maximum(earlier,later)-m
def oracle(A,t):
 g=rng.normal(size=(m+n,t))
 return g,np.vstack((A@g[m:],A.T@g[:m]))
def first(A):
 B=np.zeros_like(A)
 L=mask.copy()
 for _ in range(3):
  r=L.sum(axis=1)<=4;c=L.sum(axis=0)<=4
  g,y=oracle(A,22)
  y[:m]-=B@g[m:];y[m:]-=B.T@g[:m]
  for flip,i in [(0,i) for i in np.flatnonzero(r & L.any(1))]+[(1,j) for j in np.flatnonzero(c & L.any(0))]:
   neigh=np.flatnonzero((L.T if flip else L)[i])
   a=g[neigh+(0 if flip else m)]
   co=np.linalg.lstsq(a.T,y[i+(m if flip else 0)],rcond=None)[0]
   keep=~r[neigh] if flip else np.ones(len(neigh),bool)
   (B.T if flip else B)[i,neigh[keep]]=co[keep]
  L[r]=False;L[:,c]=False
 assert not L.any()
 return B
def correct(A,B,t):
 g,y=oracle(A,t)
 y[:m]-=B@g[m:];y[m:]-=B.T@g[:m]
 C=B.copy()
 C[I,J]+=np.sum(y[earlier]*g[later],axis=1)/np.sum(g[later]**2,axis=1)
 return C
DENSE=rng.standard_normal(mask.shape)
SPIKE=DENSE*mask;SPIKE[1,1]=1.
assert not mask[1,1]
with open('data/forest.csv','w') as f:
 out=csv.writer(f);out.writerow(['noise','rep','coarse','t43','t83','t163'])
 for label,A in [('dense',DENSE),('single',SPIKE)]:
  D=np.sum(A[~mask]**2)
  for rep in range(256):
   B=first(A)
   out.writerow([label,rep,*[np.sum((A-C)[mask]**2)/D for C in [B]+[correct(A,B,t) for t in (43,83,163)]]])
A=mask*DENSE
assert np.linalg.norm(correct(A,first(A),43)-A)<1e-10
print('Three peeling layers. Both noise models tested. The supported control passed.')
