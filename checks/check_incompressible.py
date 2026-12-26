"""Checks for Theorem 1.4 (volume-preserving deformations): M_3 exactly, M_n by optimisation, Lemma 3.7."""
import numpy as np, sympy as sp
from scipy.optimize import minimize

# M_3 = (18 + 3 sqrt 3)/11, exact
s = sp.symbols('s', positive=True)
quot = (2*s**2 + s**-4 - 3)/(2*(s - 1)**2 + (s**-2 - 1)**2)
rho = (s + 1)**2*(2*s**2 + 1)/(2*s**4 + s**2 + 2*s + 1)
drho = -4*s*(s + 1)*(s**2 + s + 1)*(2*s**2 - 2*s - 1)/(2*s**4 + s**2 + 2*s + 1)**2
M3 = (18 + 3*sp.sqrt(3))/11
assert sp.simplify(quot - rho) == 0 and sp.simplify(sp.diff(rho, s) - drho) == 0
assert sp.simplify(rho.subs(s, (1 + sp.sqrt(3))/2) - M3) == 0
assert rho.subs(s, sp.Rational(3, 2)) == sp.Rational(275, 131)
print('M_3 =', M3, '=', sp.N(M3), ' exact: PASS')

# M_n: free maximisation over all v > 0 with product 1 (floating point, not a proof)
np.seterr(all='ignore')  # the line search may leave the range of exp
rng = np.random.default_rng(0)
def ratio(x):
    v = np.exp(np.append(x, -x.sum()))
    return ((v**2).sum() - len(v))/((v - 1)**2).sum()
for n in range(2, 9):
    best = 0
    for _ in range(40):
        o = minimize(lambda x: -ratio(x), rng.normal(size=n-1)*rng.uniform(.2, 2), method='BFGS')
        if np.abs(o.x).max() > 1e-3: best = max(best, -o.fun)
    print('n = %d   M_n = %.6f   K_n = %.6f' % (n, best, 1 + np.sqrt(n - 1)))
    if n == 3: assert abs(best - float(M3)) < 1e-6

# Lemma 3.7: 2^(n-1) matrices with determinant 1, singular values v and mean I
def tree(v):
    n = len(v)
    if n == 1: return [np.eye(1)]
    v = np.sort(v)[::-1]; p = v[0]*v[-1]; d = np.r_[1, p, v[1:-1]]
    beta = np.sqrt((v[0]**2 - 1)*(1 - v[-1]**2)); out = []
    for G in tree(np.r_[p, v[1:-1]]):
        T = np.eye(n); T[1:, 1:] = G
        U, S, Vt = np.linalg.svd(T)
        perm = np.zeros((n, n)); perm[np.arange(n), np.argsort(-d)] = 1
        U, V = U@perm, Vt.T@perm
        assert abs(U@np.diag(d)@V.T - T).max() < 1e-9
        out += [T@(np.eye(n) + e*beta*np.outer(V[:, 0], V[:, 1])) for e in (1, -1)]
    return out
err = 0
for n in range(2, 7):
    for _ in range(100):
        x = rng.normal(size=n); v = np.exp(x - x.mean()); L = tree(v)
        assert len(L) == 2**(n - 1)
        err = max(err, abs(sum(L)/len(L) - np.eye(n)).max(), max(abs(np.linalg.det(F) - 1) for F in L),
                  max(abs(np.linalg.svd(F)[1] - np.sort(v)[::-1]).max() for F in L))
assert err < 1e-10
print('Lemma 3.7: 500 random v, n = 2..6, largest error %.1e: PASS' % err)
