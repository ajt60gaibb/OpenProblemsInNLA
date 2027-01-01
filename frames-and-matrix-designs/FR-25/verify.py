"""Order-nine certificate from magna2645, issue #564, FR-25, §6.

The contributor credits ChatGPT 6.3 Astra for the draft. Run python3 verify.py
with the adjacent fr25-9.txt. The checks require assertions.
"""
from pathlib import Path
import sys


def read(p):
    it = iter(map(int, Path(p).read_text().split()))
    n, d = next(it), next(it)
    assert 2 <= n <= 32 and d > 0

    def block():
        return [[(next(it), next(it)) for j in range(n)] for i in range(n)]

    u, s = block(), block()
    assert next(it, None) is None
    return n, d, u, s


def dot(v, w):
    return sum(x*y for z, t in zip(v, w) for x, y in zip(z, t))


def imaginary_dot(v,w):
    return sum(x*b-y*a for (x,y),(a,b) in zip(v,w))


def flat(a):
    return [x for row in a for x in row]


def gram_defect(a, d):
    cols = list(zip(*a))
    return sum((dot(v,w)-int(i==j)*d*d)**2 + imaginary_dot(v,w)**2
               for i,v in enumerate(cols) for j,w in enumerate(cols))


def kth_basis(n):
    # (row, column, real, imaginary) of nonzero entries.
    for a in range(n):
        yield [(a,a,0,1)]
        for b in range(a):
            yield [(a,b,1,0),(b,a,-1,0)]
            yield [(a,b,0,1),(b,a,0,1)]


def right_times(a, k):
    n = len(a)
    z = [(0,0)]*(n*n)
    for j,i,c,e in k:
        for r,row in enumerate(a):
            x,y = row[j]
            z[n*r+i] = (x*c-y*e, x*e+y*c)
    return z


def derivatives(n,u,s):
    # f(K,T) = -<u exp(K),s .* exp(iT)>_real. Input scaled by d.
    # Return gradient and twice the Hessian, both scaled by d^2.
    ks = list(kth_basis(n))
    U, S = flat(u), flat(s)
    t = [n*i+j for i in range(1,n) for j in range(1,n)]
    uk = [right_times(u,k) for k in ks]
    sk = [right_times(s,k) for k in ks]
    g = [-dot(v,S) for v in uk] + [imaginary_dot([U[j]],[S[j]]) for j in t]
    H = [[0]*len(g) for _ in g]
    for i,v in enumerate(uk):
        for j,w in enumerate(uk):
            H[i][j] = dot(v,sk[j])+dot(w,sk[i])
        for j,b in enumerate(t,len(ks)):
            H[i][j] = H[j][i] = 2*imaginary_dot([v[b]],[S[b]])
    for i,b in enumerate(t,len(ks)):
        H[i][i] = 2*dot([U[b]],[S[b]])
    return g,H,[len(k) for k in ks]+[1]*len(t)


def positive(h):
    """Symmetric fraction-free elimination. Pivots are the leading principal minors."""
    m = len(h)
    prev = 1
    for k in range(m):
        a = h[k][k]
        if a <= 0:
            raise ArithmeticError(('nonpositive pivot', k))
        for i in range(k+1,m):
            b = h[i][k]
            for j in range(k+1,i+1):
                t = a*h[i][j] - b*h[j][k]
                value, remainder = divmod(t,prev)
                if remainder:
                    raise ArithmeticError(('inexact division', k,i,j))
                h[i][j] = value
        prev = a
    print('positive leading minors', m, 'last bit length', prev.bit_length())


def check(filename, bound=10000, precision=13):
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    n,d,u,s = read(filename)
    assert all(s[i][0]==s[0][i]==(d,0) for i in range(n))
    def_s = sum((x*x+y*y-d*d)**2 for x,y in flat(s))
    def_u = gram_defect(u,d)
    g,H,w = derivatives(n,u,s)
    def_g = sum(y*y for y in g)
    f = dot(flat(u),flat(s))
    print('n', n, 'd', d, 'parameters', len(w))
    print('unitarity squared * d^4', def_u)
    print('phase deficiency squared * d^4', def_s)
    print('gradient coordinate squared * d^4', def_g)
    print('joint objective * d^2', f)
    assert max(def_u,def_s,def_g)*10**(2*precision) <= d**4
    if n == 9:
        assert 2698*d*d < f*100 < 2699*d*d
        assert min(a*a+b*b for a,b in flat(u))*100 > 9*d*d
        assert max(def_u,def_s)*10**28 <= d**4 and def_g*10**28 <= 4*d**4
    assert f>0 and (f*10**10 + d*d)**2 < n**3*d**4*10**20
    # 2*d^2*bound*(Hessian - diag(w)/bound).
    # Remove the common gcd of the two integer multipliers.
    from math import gcd
    c = gcd(2*d*d,bound)
    H = [[v*(bound//c) - ((2*d*d//c)*w[i] if i==j else 0)
          for j,v in enumerate(row)] for i,row in enumerate(H)]
    assert H == list(map(list,zip(*H)))
    print('testing Hessian lower bound', 1, '/', bound, flush=True)
    positive(H)
    print('OK')


if __name__ == '__main__':
    if len(sys.argv)==1:
        check(Path(__file__).with_name('fr25-9.txt'))
    else:
        check(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
