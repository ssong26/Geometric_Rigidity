"""Checks of the identities and numbers in rigidity_constant.tex (exact where possible)."""
import itertools, numpy as np, sympy as sp
q,a,z,b,t,P=sp.symbols('q a z b t P',positive=True)
print('constant term', sp.expand((q**2+1)*(q+2)-2-q*(1+q)**2)==0)
v1,v2=sp.symbols('v1 v2'); print('n=2', sp.expand(v1**2+v2**2-4*(v1+v2)+2*v1*v2+4-(v1+v2-2)**2)==0)
rng=np.random.default_rng(1)
def so_dist2(F):   # brute definition through SVD with sign, valid for every det
    U,s,V=np.linalg.svd(F); d=np.sign(np.linalg.det(U)*np.linalg.det(V)); D=np.ones(len(s)); D[-1]=d
    R=U@np.diag(D)@V; assert np.linalg.det(R)>0; return ((F-R)**2).sum()
for n in range(2,7):
    Q=np.sqrt(n-1); K=1+Q; err=0; mn=9e9
    for _ in range(4000):
        F=rng.normal(size=(n,n))*rng.uniform(.2,2)+np.eye(n)*rng.uniform(0,1.5)
        if np.linalg.det(F)<0: F[0]*=-1
        v=np.linalg.svd(F,compute_uv=False)
        h=Q*(v**2).sum()-2*K*v.sum()+2*v.prod()+Q*K**2
        lhs=K*so_dist2(F)-((F-np.eye(n))**2).sum(); rhs=h+2*(np.trace(F)-n-np.linalg.det(F)+1)
        err=max(err,abs(lhs-rhs)/(1+abs(lhs))); mn=min(mn,h)
    # laminate
    s=1+1/Q; al=np.sqrt(s*s-1); I=np.eye(n)
    def ratio(de,t):
        v=al*I[0]-(1-de)*I[-1]; A=I+np.outer(v,I[-1]); L=[A]
        for j in range(1,n-1):
            M=[]
            for F in L:
                k=np.linalg.svd(F[:n-1])[2][-1]
                M+=[F+al*np.outer(I[j],k),F-al*np.outer(I[j],k)]
            L=M
        for F in L:
            assert abs(np.linalg.det(F)-de)<1e-9 and abs(((F-I)**2).sum()-(2*K-2*de+de**2))<1e-9
            assert so_dist2(F)<=1+(1+de)**2+1e-9
        assert np.allclose(sum(L)/len(L),A)
        B=I-t/(1-t)*np.outer(v,I[-1]); assert np.allclose(t*A+(1-t)*B,I) and np.linalg.det(B)>0
        num=t*np.mean([((F-I)**2).sum() for F in L])+(1-t)*((B-I)**2).sum()
        return num/(t*np.mean([so_dist2(F) for F in L])+(1-t)*so_dist2(B))
    print(n,'identity err %.1e  min h %.3g  K %.6f  laminate %.6f'%(err,mn,K,ratio(1e-6,1e-6)))

# Proposition 4.1: identity (4.1), the bound on sum e_k, det F > 0; and the n = 2 identity without det F >= 0
import math
from itertools import combinations
import numpy as _np
_g = _np.random.default_rng(1)
def _ek(d, k): return sum(math.prod(c) for c in combinations(d, k))
err = err2 = 0.0; slack = 1e9; used = 0
for n in range(2, 8):
    c = sum(math.comb(n, k) * n ** (-k / 2) for k in range(3, n + 1))
    for _ in range(3000):
        Q, _r = _np.linalg.qr(_g.normal(size=(n, n)))
        if _np.linalg.det(Q) < 0: Q[:, 0] *= -1
        F = Q + _g.normal(size=(n, n)) * _g.random() * 0.6 / n
        s = _np.linalg.svd(F, compute_uv=False)
        if _np.linalg.det(F) < 0: s[-1] *= -1
        d = s - 1; d2 = (d ** 2).sum()
        if d2 >= 1: continue
        used += 1
        assert _np.linalg.det(F) > 0
        S = sum(_ek(d, k) for k in range(3, n + 1))
        br = 2 * (_np.trace(F) - n - (_np.linalg.det(F) - 1))
        err = max(err, abs(2 * d2 - ((F - _np.eye(n)) ** 2).sum() - d.sum() ** 2 - 2 * S - br))
        slack = min(slack, c * d2 ** 1.5 + 1e-13 - abs(S))
for _ in range(20000):
    F = _g.normal(size=(2, 2)) * 2; D = _np.linalg.det(F); s = _np.linalg.svd(F, compute_uv=False)
    if D < 0: s[-1] *= -1
    t = math.sqrt(max(0.0, (F ** 2).sum() + 2 * D))
    err2 = max(err2, abs(2 * ((s - 1) ** 2).sum() - ((F - _np.eye(2)) ** 2).sum() - (t - 2) ** 2 - 2 * (_np.trace(F) - 2 - D + 1)))
print("Prop 4.1: matrices", used, "identity error", err, "min slack", slack, "| n=2 without det:", err2)
assert err < 1e-11 and err2 < 1e-10 and slack >= 0
