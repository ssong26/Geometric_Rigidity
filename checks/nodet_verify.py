"""Laminates without a determinant condition, n=3: exact 8/3 example and the stored 16-leaf laminate."""
import itertools, os
import numpy as np
from fractions import Fraction as Q
from scipy.spatial.transform import Rotation
def dist2_exact(d):  # diagonal d: nearest rotation is a diagonal sign matrix of determinant 1
    return min(sum((x-e)**2 for x,e in zip(d,s)) for s in itertools.product((1,-1),repeat=3) if s[0]*s[1]*s[2]==1)
L=[(Q(13,5),Q(1),Q(-11,5)),(Q(-3,5),Q(1),Q(-11,5))]
print('exact ratio',sum(sum((x-1)**2 for x in d) for d in L)/sum(dist2_exact(d) for d in L))
p=np.load(os.path.join(os.path.dirname(os.path.abspath(__file__)),'nodet_depth4.npy')); I=np.eye(3)
F=[(1.,I+np.outer(p[:3],p[3:6]))]; k=6
for _ in range(4):
    P,M=[],[]
    for w,X in F:
        q=p[k:k+7]; k+=7; l=1/(1+np.exp(-q[0])); R=np.outer(q[1:4],q[4:7]/np.linalg.norm(q[4:7]))
        P.append((w*l,X+(1-l)*R)); M.append((w*(1-l),X-l*R))
    F=P+M
A=I+np.outer(p[:3],p[3:6]); assert np.allclose(sum(w*X for w,X in F),A)
def d2(X):  # scipy's Kabsch solver, independent of the SVD formula in the search
    R=Rotation.align_vectors(X.T,I)[0].as_matrix(); assert np.linalg.det(R)>0
    return ((X-R)**2).sum()
print('16 leaves, float ratio',sum(w*((X-I)**2).sum() for w,X in F)/sum(w*d2(X) for w,X in F),'max |F|',max(np.linalg.norm(X) for _,X in F))
