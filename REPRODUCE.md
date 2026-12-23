# Reproduce the checks

## Lean

Run from a clean checkout or an extracted archive. The proof checks require Git, Python ≥ 3.10 and elan with its Lean and Lake shims on PATH. The optional simulations have their own dependencies below.

```sh
python3 verify.py
```

The [driver](verify.py) validates [SHA256SUMS](SHA256SUMS), the source inventory, [Lean pin](lean/lean-toolchain) and [lockfile](lean/lake-manifest.json) against [lakefile.toml](lean/lakefile.toml). By default it runs `lake +leanprover/lean4:v4.33.1 --keep-toolchain exe cache get` inside `lean`. Leave the lockfile in place. The program checks all nine Git revisions and the compiler version before building. Mathlib is pinned at `0df444a360eaa60ab8c11dca51a86af692955474`.

Alternatively point `MATHLIB_PACKAGES` at the absolute path of an already populated Lake packages directory with those nine checkouts and their compiled libraries. The reference run used this offline mode on Linux x86-64 with [these versions](logs/environment.txt). Cached compiler and dependency objects are trusted. The reference run tests neither installation from an empty machine nor downloading through a network proxy.

The driver clears the inherited Lean search path and writes project objects into a fresh temporary directory. It compiles each file in [import order](lean/modules.txt) with warnings treated as errors. [Inspect.lean](checks/Inspect.lean) visits each project constant and collects transitive axioms, allowing only `propext`, `Classical.choice` and `Quot.sound`. [Statements.lean](checks/Statements.lean) checks the declarations displayed in [the guide](SCOPE.md). The driver compares the newly produced axiom and declaration inventories exactly and the statement output up to whitespace. The guide's named references are checked mechanically for presence. Interpreting them still requires reading the proofs.

Negative fixtures in a temporary directory test a changed source, dependency drift, a dropped axiom report, an unapproved axiom in a report, a missing module, a placeholder, a false proof and an unused project axiom. Expected output includes

```text
All 8 negative tests passed.
PASS 15 modules, 204 entries, 204 distinct names, 162 theorem entries
78 theorem types and axiom reports, 17 definition or inductive displays.
```

It then builds the modules listed in [full.txt](lean/full.txt), which prove the reduction from the matrix model to fresh Gaussian vectors, checks the axioms of all their constants with [Full.lean](checks/Full.lean) and compares the displayed statements with [the saved report](logs/full.log).

The 162 entries include generated theorems. [Saved logs](logs/inspection.log) and the [type listing](logs/statements.log) can also be examined without Lean. `python3 verify.py --audit` checks the file hashes, inventory, saved axiom reports and reported finite values using the Python standard library. A matching manifest ensures consistency with the supplied files. It does not authenticate the download.

## Figure and examples

Use Python 3.12, preferably 3.12.11. Choose a new output directory outside the repository.

```sh
python3.12 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
python verify.py --reproduce ../spike-run
```

This includes the proof checks. The following steps run with one BLAS thread.

1. [check.py](illustrations/check.py) checks [products.py](illustrations/products.py) on dense symmetric matrices formed as (Z+Zᵀ)/√(2d) plus a spike, with independent standard normal entries in Z. Seed 93508, d ∈ {17,32,95}, strengths 0, √2 and 2, prefixes 1–10 and tuning √2 or 1.8 give 180 comparisons. The program checks the query count, orthogonality, tridiagonal reconstruction, (16) and (21) using the actual hidden direction, (15) by a scalar recurrence, the unit length of the direct readout, and (23) against independent spectral evaluation using first-kind Chebyshev polynomials. Absolute tolerances range from 10⁻¹⁴ to 10⁻⁹. It also tests zero residuals and the first crossing for [1.2,1.9]. The scan helper omits the independent initial alarm in Theorem 3. It does not compute a finite-sample null crossing probability.
2. [experiment.py](illustrations/experiment.py) generates [curves.json](examples/curves.json) with seed 24681. For d = 2¹² and 2²⁴ it draws 30,000 independent runs per hypothesis in batches of 2,000, through dates 18 and 30 respectively. Within each run all budgets share a history. At date j the one-dimensional active list starts at √d times a uniform coordinate. Conditional draws use (7) initially and (8)–(10) with h = d−j and h−1 perpendicular chi-square degrees. Store diagonal Dⱼ√(2/d) and off-diagonal √(L/d). This needs no dense array. The last diagonal is unknown and does not enter a degree-j polynomial applied to the first basis vector.
3. The testing score is (15) at √2 under both hypotheses. The actual generating strength is zero or √2. `null` and `power` use only the final score. `guarded_null` and `guarded` retain earlier scores with penalty √(log d) from (24). Both use the limiting 95th normal percentile. `success` tests squared overlap strictly above 1/4 with the normalized filter (23). `mean` records mean squared overlap and is unplotted. The printed `power max absolute error` refers to the final score only.
4. [figure.py](illustrations/figure.py) uses the two guarded power series and the two success series, with crosses for final-score changes above .02. The continuous curves evaluate (2) by quadrature over |G| from 0 to 12 with requested absolute tolerance 10⁻¹⁰ and (4) by a normal tail. The omitted normal mass is below 4×10⁻³³. The tolerance is a numerical setting. No enclosure of quadrature or floating-point error is required by the proofs.
5. [report.py](illustrations/report.py) checks dimensions, date ranges, levels, guard dominance, integer counts, per-date binomial standard errors and the rounded numbers quoted in §6. Expect guarded null frequencies .0470–.0524. At d = 4096 the final score gives .929 at 13 and .533 at 18, with .989 for the guarded test at 18. [Reference output](logs/illustrations.log) includes hashes of the data and [figure](examples/power.pdf). The script prints regenerated hashes. Floating-point libraries can affect last digits and file hashes across platforms.

All simulations and finite comparisons are illustrations. They neither calibrate the analytical tests nor certify a mathematical hypothesis.
