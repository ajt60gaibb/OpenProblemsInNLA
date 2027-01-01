# Nima Sahraneshinsamani
import sympy as s
x=s.Symbol('x')
for k in (2,3,4,6,8):
 T=s.eye(k)*s.Rational(3,2)
 for j in range(1,k):
  T[j-1,j]=T[j,j-1]=s.Rational(1,8 if j!=2 else 2**15)
 e=s.eye(k)[:,0];last=s.eye(k)[:,-1];B=T.inv()
 for roots in [[1]*k,[2]*k,[1+s.Rational(i,k) for i in range(k)]]:
  v=e;d=s.S.One
  for r in roots:
   v=v-T*v/r;d=-d/r
  d*=(T**(k-1))[k-1,0]
  assert (B*v)[-1]-d==B[-1,0]
  assert (B**2)[-1,0]==B[-1,0]*B.trace()
  assert (B**3)[-1,0]==B[-1,0]*(B.trace()**2+(B**2).trace())/2
  for mode in ('orthogonal','duplicate'):
   Q=s.eye(k+1)[:,:k]
   if mode=='duplicate':Q[:,k-1]=Q[:,0]
   A=T.row_join(last/7).col_join((last.T/7).row_join(s.Matrix([[s.Rational(3,2)]])))
   R=s.Matrix(k,k,lambda i,j: Q[:,i].dot(Q[:,j]) if i<j else 0)
   h=(A*Q-Q*T)*last;g=Q.T*h;E=A*Q-Q*T-h*last.T;F=T*R-R*T-g*last.T
   a=Q*e;w=e;u=s.zeros(k+1,1);z=s.zeros(k,1)
   for r in roots:
    a=a-A*a/r;u=u-A*u/r+E*w/r;z=z-T*z/r+F*w/r;w=w-T*w/r
   assert Q*v+h*d==a+u and R*v+g*d==z
   assert (a+u).dot(a+u)==v.dot(v)+d*d*h.dot(h)+2*v.dot(z)
   if mode=='orthogonal':
    assert z.is_zero_matrix and u.is_zero_matrix
    assert a.dot(a)>v.dot(v)
   else: assert g!=s.zeros(k,1)
 print(k,'last-coordinate, cofactor, signed boundary, energy and negative control OK')
