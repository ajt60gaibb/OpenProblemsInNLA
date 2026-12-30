"""AI-20. Sum the pivot paths of two four-by-four matrices in exact arithmetic."""
from fractions import Fraction as F

def trace_after(A,k):
    n=len(A)
    tr=sum(A[i][i] for i in range(n))
    if k==0:
        return tr
    ans=F(0)
    for i in range(n):
        keep=[j for j in range(n) if j!=i]
        C=[[A[j][l]-A[j][i]*A[i][l]/A[i][i] for l in keep] for j in keep]
        ans+=A[i][i]*trace_after(C,k-1)
    return ans/tr

D=[[F(a if i==j else 0) for j in range(4)] for i,a in enumerate((10,30,1,1))]
A=[row.copy() for row in D]
A[0][:2]=[F(20),F(-10)]
A[1][:2]=[F(-10),F(20)]
for k in (1,2,3):
    d,a=trace_after(D,k),trace_after(A,k)
    print(f'k={k} F(D)={d} F(A)={a} difference={a-d} ratio={a/d}')
    assert ((k==1 and a==d) or (k==2 and a>d) or (k==3 and a<d))
