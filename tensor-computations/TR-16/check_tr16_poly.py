# From magna2645, issue #564, Appendix A (TR-16). Research draft by ChatGPT 6.3 Astra.
import sympy as S

X, s, Y, Z = S.symbols("X s Y Z")
q = (1 - 2*s)**2
N = X**3-X**2+(2-3*q)*X+q
A = X**2+2*X-3*q
B = 3*X**2+2*X+3*q
C = 9*X**3-X**2+(2-3*q)*X+9*q
R = (X-1)*A
T = 2*X*(A.diff(X)*B-B.diff(X)*A)
M = (6*N**2*B**2-6*R*N*B**2+R**2*B**2+4*T*R*N+2*A**2*C*N)*(X+s)+(5*X-s)*A*R*N*B
P = S.Poly(M, X, s, domain=S.ZZ)
assert P.degree_list() == (11, 9)
for a,b in [(1+Y,1),(Y,1+Y)]:
    for c,d in [(Z,2*(1+Z)),(1+2*Z,2*(1+Z))]:
        # b^11 d^9 P(a/b,c/d). Use polynomial multiplication throughout.
        Q = S.Poly(0,Y,Z,domain=S.ZZ)
        def power(x,k):
            return S.Poly(x,Y,Z,domain=S.ZZ)**k
        for (i,j),coef in P.terms():
            Q += coef*power(a,i)*power(b,11-i)*power(c,j)*power(d,9-j)
        assert Q and all(v>0 for v in Q.coeffs())
        print(a,b,c,d,len(Q.coeffs()),min(Q.coeffs()),max(Q.coeffs()))
print("PASS")
