# Adaptive spike queries

Proof companion to *Detecting and Estimating a Spike by Adaptive Matrix Products* by Joshua Nunley.

How many exact products with one noisy symmetric matrix reveal a signal? For a fixed rank-one spike of strength λ > 1, detection becomes possible around (log d)/(4 log λ) products. Learning the direction takes twice as many to leading order. A third result gives the cost of using one sequential test at every strength in a compact interval above one.

[Figure 1](examples/power.pdf) shows why even a good sequence of products can lose testing power if only the last score is saved. [The example code](illustrations/products.py) uses a product callback and returns estimates in the computed basis.

## What is checked

* [Theorem guide](SCOPE.md) connects the three proofs to 78 named Lean results, gives the assumptions and identifies the written steps. The reduction from arbitrary adaptive queries of the spiked matrix to fresh Gaussian vectors is proved in Lean from the matrix model onward. The couplings and statistical limits still need human mathematical review. None of the three statistical theorems is formalized end to end yet.
* [Reproduction guide](REPRODUCE.md) describes the independent matrix checks, the simulated histories and how to recreate the figure. The values in [curves.json](examples/curves.json) illustrate the paper. No theorem depends on their values.

With Python 3.10 or later, Git and elan on your path, run this command at the repository root.

```sh
python3 verify.py
```

The first run needs network access for the pinned Lean and Mathlib packages or a [prepared cache](REPRODUCE.md). The verifier rebuilds all Lean modules in an empty object directory, checks declarations and axioms against the saved logs and runs eight negative tests. For a quick check with only Python, `python3 verify.py --audit` reads the saved evidence. To regenerate the illustrations as well, follow [the full instructions](REPRODUCE.md).

The paper specifies exact real products. The programs use floating point and offer no numerical stability or finite-sample optimality guarantee. OpenAI Codex (GPT-6) contributed to the proofs, formalization, examples and documentation under the author's direction.
