"""Finite diagnostics. No generated value is a theorem assumption."""
import numpy as np
from products import chain, direct, polynomial, scan, score, weights


def dense():
    rng = np.random.default_rng(93508)
    count = 0
    for d in [17,32,95]:
        for strength in [0.,np.sqrt(2.),2.]:
            Y = rng.standard_normal((d,d))
            Y = (Y+Y.T)/np.sqrt(2*d)
            v = rng.standard_normal(d)
            v /= np.linalg.norm(v)
            Y += strength*np.outer(v,v)
            start = rng.standard_normal(d)
            T = 10
            seen = []
            def product(x):
                seen.append(x)
                return Y@x
            Q,diag,off = chain(product,start,T)
            assert len(seen)==T
            assert np.allclose(np.stack(seen).T,Q[:,:T],rtol=0,atol=1e-14)
            assert np.allclose(Q.T@Q,np.eye(T+1),rtol=0,atol=1e-12)
            h = np.diag(np.append(diag,0.))+np.diag(off,1)+np.diag(off,-1)
            assert np.max(np.abs(Y@Q[:,:T]-Q@h[:,:T])) < 1e-12
            coords = Q.T@v
            for j in range(1,T+1):
                # Residual identity with the true perpendicular length,
                # which is available here only for the validation.
                r = v - Q[:,:j]@coords[:j]
                r /= np.linalg.norm(r)
                residual = Y@Q[:,j-1]
                residual -= Q[:,:j]@(Q[:,:j].T@residual)
                L = d*off[j-1]**2
                H = d*np.linalg.norm(residual-r*(r@residual))**2
                remain = 1-np.sum(coords[:j]**2)
                assert abs(coords[j]**2-(L-H)*remain/L)<1e-12
                pt = 1-remain
                pnew = pt+coords[j]**2
                assert abs(pnew/(1-pnew)-pt/(1-pt)-(L-H)/(H*remain))<1e-9
                for lam in [np.sqrt(2.),1.8]:
                    # Independent spectral polynomial evaluation.
                    values,V = np.linalg.eigh(Y)
                    z = lam+1/lam
                    coef = np.polynomial.chebyshev.chebval
                    def U(x,k):
                        # U_k(x) = 2 sum T_{k-2i}(x), halving the constant term.
                        a = np.zeros(k+1)
                        a[k::-2]=2
                        a[0]/=2
                        return coef(x,a)
                    f = sum(U(values/2,k)*U(z/2,k) for k in range(j+1))
                    e = V @ (f*(V.T@Q[:,0]))
                    e /= np.linalg.norm(e)
                    p = polynomial(diag[:j],off[:j],lam)
                    assert np.linalg.norm(Q[:,:j+1] @ p - e) < 1e-9
                    q = direct(d,diag[:j],off[:j],lam)
                    assert abs(np.linalg.norm(q)-1)<1e-12
                    # Check the scalar recurrence used by the plotted simulation.
                    u = t = 0.
                    for k in range(j):
                        D = np.sqrt(d/2)*diag[k]
                        E = (d*off[k]**2-(d-k-1))/np.sqrt(2*(d-k-1))
                        u = u/lam**2 + D + lam*E
                        t = t/lam**4 + 1+lam**2
                    assert abs(score(d,diag[:j],off[:j],lam)-u/np.sqrt(t))<1e-11
                    count += 1
            tau = scan(d,diag,off,(1.2,1.9))
            exceed = [j for j in range(1,T+1) if score(d,diag[:j],off[:j],
                      np.clip(d**(1/(4*j)),1.2,1.9))>np.sqrt(2*np.log(np.log(d)))]
            assert tau==(exceed[0] if exceed else None)
    assert count==180
    print("Dense matrix checks passed for",count,"dimension, strength, prefix and tuning choices.")


def edge_cases():
    assert np.array_equal(direct(10,np.array([-1.]),np.array([.1]),2.),[1.,0.])
    try:
        chain(lambda x:x,np.array([1.,0.,0.]),1)
    except ArithmeticError:
        pass
    else:
        raise AssertionError("missed exact breakdown")
    for lam in [1.1,1.4,3.]:
        for t in [1,2,7,21]:
            assert abs(np.linalg.norm(weights(t,lam))-1)<1.e-12
    print("Readout fallback, breakdown and score normalization passed.")


if __name__=="__main__":
    edge_cases()
    dense()
