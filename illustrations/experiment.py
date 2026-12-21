"""Simulate Lanczos at a random start by sampling the unexplored GOE block.
All figures are conditional-sampling simulations, without an explicit d by d array.
Run with the destination directory as the argument. Use one BLAS thread.
"""
from pathlib import Path
import json, sys
import numpy as np
from scipy.integrate import quad
from scipy.special import ndtr, ndtri

SEED = 24681
LAMBDA = np.sqrt(2.0)
R = 1 - LAMBDA ** -2
N = 30000
P = .05
ETA = R / 2


def trial(rng, d, horizon, n, alt):
    strength = LAMBDA if alt else 0.0
    z = rng.normal(size=n)
    z *= np.sqrt(d / (z*z + rng.chisquare(d-1, size=n)))
    hidden = z[:, None]
    p = z*z / d
    test = np.zeros(n)
    w2 = 0.0
    prev = np.zeros((n, horizon+1))
    now = np.zeros_like(prev)
    now[:, 0] = 1
    filt = now.copy()
    diag = np.zeros_like(prev)
    off = np.zeros_like(prev)
    v0, v1 = 0.0, 1.0
    values = []
    best_prior = np.full(n, -np.inf)
    for j in range(horizon):
        # The column orthogonal to queried vectors has only the latest
        # Lanczos direction, and the still orthogonally invariant residual.
        diagonal = strength*(z*z/d) + rng.normal(size=n)*np.sqrt(2/d)
        diag[:, j] = diagonal
        g = rng.normal(size=n)
        remaining = d-j-1
        beta = g + strength*z*np.sqrt(1-p)
        length2 = rng.chisquare(remaining-1, size=n) + beta*beta
        off[:, j] = np.sqrt(length2/d)
        z = beta*np.sqrt(d*(1-p)/length2)
        p += z*z/d
        assert (p <= 1).all()
        hidden = np.column_stack((hidden, z))
        # Gaussian score for the testing problem. Use its limiting null cutoff.
        test = test / LAMBDA**2 + diagonal*np.sqrt(d/2) + LAMBDA*(length2-remaining)/np.sqrt(2*remaining)
        w2 = w2/LAMBDA**4 + 1 + LAMBDA**2
        stat = test / np.sqrt(w2)
        detected = stat > -ndtri(P)
        guarded = np.maximum(stat, best_prior - np.sqrt(np.log(d))) > -ndtri(P)
        best_prior = np.maximum(best_prior, stat)
        nf = diag*now - prev
        nf[:, 1:] += off[:, :-1]*now[:, :-1]
        nf[:, :-1] += off[:, :-1]*now[:, 1:]
        prev, now = now, nf
        v0, v1 = v1, (LAMBDA+1/LAMBDA)*v1 - v0
        filt += v1*now
        score = (filt[:, :j+2]*hidden).sum(axis=1)**2 / (d*np.sum(filt**2, axis=1))
        assert np.isfinite(score).all() and score.max() <= 1.00000001
        values.append([detected.sum(), (score > ETA).sum(), score.sum(), guarded.sum()])
    return np.array(values)


def simulate(d, horizon, rng):
    totals = []
    for alt in [False, True]:
        total = np.zeros((horizon, 4))
        for pos in range(0, N, 2000):
            total += trial(rng, d, horizon, min(N-pos, 2000), alt)
        totals.append(total/N)
    return dict(null=totals[0][:, 0].tolist(), power=totals[1][:, 0].tolist(),
                success=totals[1][:, 1].tolist(), mean=totals[1][:, 2].tolist(),
                guarded_null=totals[0][:, 3].tolist(), guarded=totals[1][:, 3].tolist())


def limits(d, ts):
    vals = []
    for t in ts:
        s = LAMBDA**(2*t)
        h = s/np.sqrt(2*d*R**3)
        # Integrate against the absolute standard normal density.
        power = quad(lambda g: ndtr(ndtri(P)+h*g*g)*np.sqrt(2/np.pi)*np.exp(-g*g/2), 0, 12,
                     points=[min(11, 1/np.sqrt(h))], epsabs=1e-10)[0]
        success = 2*ndtr(-np.sqrt(d*R**3*ETA/(R-ETA)/s))
        vals.append([power, success])
    return np.array(vals)


def run(folder):
    rng = np.random.default_rng(SEED)
    data = dict(seed=SEED, n=N, strength=LAMBDA, threshold=ETA, level=P, runs={})
    for exponent in (12, 24):
        d = 2**exponent
        n = exponent + 6
        out = simulate(d, n, rng)
        data["runs"][str(exponent)] = out
        print("guarded", min(out["guarded_null"]), max(out["guarded_null"]), np.round(out["guarded"], 4))
        vals = limits(d, np.arange(1,n+1))
        print(exponent, "level range", min(out["null"]), max(out["null"]))
        for col,name in enumerate(["power","success"]):
            err = abs(vals[:, col] - np.array(out[name]))
            print(name, "max absolute error", err.max(), "at", np.argmax(err)+1)
    (folder/"curves.json").write_text(json.dumps(data, indent=2)+"\n")


if __name__ == "__main__":
    run(Path(sys.argv[1]))
