"""Examples for real symmetric products. Ordinal j is one-based in the paper.
The routines do not give finite-precision guarantees for long Lanczos runs.
"""
import numpy as np


def chain(product, start, count):
    """Use exactly count calls, returning the basis, diagonal, and off-diagonal."""
    d = len(start)
    if not 0 < count < d or not np.linalg.norm(start):
        raise ValueError("require a nonzero start and 0 < count < dimension")
    Q = np.empty((d,count+1))
    Q[:,0] = start/np.linalg.norm(start)
    diagonal, off = np.empty(count), np.empty(count)
    for j in range(count):
        y = product(Q[:,j].copy())
        if y.shape != (d,) or not np.isfinite(y).all():
            raise ValueError("invalid product")
        diagonal[j] = Q[:,j] @ y
        basis = Q[:,:j+1]
        y = y - basis @ (basis.T @ y)
        y -= basis @ (basis.T @ y)
        off[j] = np.linalg.norm(y)
        if not off[j]:
            raise ArithmeticError("exact breakdown")
        Q[:,j+1] = y/off[j]
    return Q, diagonal, off


def weights(t, tuning):
    w = tuning**(2*np.arange(1-t,1,dtype=float))
    vector = np.stack([w, tuning*w],axis=1)
    return vector/np.linalg.norm(vector)


def score(d, diagonal, off, tuning):
    t = len(off)
    h = d - np.arange(1,t+1)
    D = np.asarray(diagonal)*np.sqrt(d/2)
    E = (d*np.asarray(off)**2-h)/np.sqrt(2*h)
    return np.sum(weights(t,tuning)*np.stack([D,E],axis=1))


def scan(d, diagonal, off, interval):
    """First scan crossing without the paper's independent initial randomization.
    Truncate the input to the desired horizon. A missing alarm returns None.
    """
    low, high = interval
    if not 1 < low < high or d < 3:
        raise ValueError("invalid interval or dimension")
    threshold = np.sqrt(2*np.log(np.log(d)))
    for t in range(1,len(off)+1):
        tuning = np.clip(d**(1/(4*t)),low,high)
        if score(d,diagonal[:t],off[:t],tuning) > threshold:
            return t
    return None


def direct(d, diagonal, off, strength):
    """Section 5.2 coefficients in the basis. The last diagonal is unavailable."""
    if not strength > 1 or len(diagonal) != len(off) or len(off)==0:
        raise ValueError("check strength and product count")
    L = d*off[-1]**2
    if L <= 0:
        raise ArithmeticError("zero residual")
    squares = np.clip(np.asarray(diagonal)/strength,0,1)
    last = np.clip((1-d/L)*(1-np.clip(np.sum(squares),0,1)),0,1)
    result = np.sqrt(np.append(squares,last))
    if not np.linalg.norm(result):
        result[0] = 1.
    return result/np.linalg.norm(result)


def polynomial(diagonal, off, strength):
    """Read the Chebyshev filter, in the basis, with zero additional queries."""
    matrix = np.diag(np.append(diagonal,0.)) + np.diag(off,1) + np.diag(off,-1)
    z = strength + 1/strength
    f = np.zeros(len(off)+1)
    f[0] = 1.
    now, prev = f.copy(), np.zeros_like(f)
    b, a = 1.,0.
    for _ in off:
        a,b = b,z*b-a
        prev, now = now,matrix @ now-prev
        f += b*now
    return f/np.linalg.norm(f)
