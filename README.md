# Adaptive spike queries

Proof companion to *Detecting and Estimating a Spike by Adaptive Matrix Products* by Joshua Nunley.

How many exact products with one noisy symmetric matrix reveal a signal? For a fixed rank-one spike of strength λ > 1, detection becomes possible around (log d)/(4 log λ) products. Learning the direction takes twice as many to leading order. A third result gives the cost of using one sequential test at every strength in a compact interval above one.

[Figure 1](examples/power.pdf) shows why even a good sequence of products can lose testing power if only the last score is saved. [The example code](illustrations/products.py) uses a product callback and returns estimates in the computed basis.

## What is checked

* [Theorem guide](SCOPE.md) connects the three proofs to 78 named Lean results, gives the assumptions and identifies the written steps. Theorem 1, on testing, and Theorem 3, on an unknown strength, are proved in Lean from the matrix model to their final statements, including the simulation of transcripts and the expansion of the deadlines. For Theorem 2, on estimation, the first claim is proved in the same way: the largest probability of a squared overlap above any level, uniformly over all horizons, and an estimate that attains it. The mean overlap and the comparison with the leading eigenline still rely on the written proof.
* [Reproduction guide](REPRODUCE.md) describes the independent matrix checks, the simulated histories and how to recreate the figure. The values in [curves.json](examples/curves.json) illustrate the paper. No theorem depends on their values.

With Python 3.10 or later, Git and elan on your path, run this command at the repository root.

```sh
python3 verify.py
```

The first run needs network access for the pinned Lean and Mathlib packages or a [prepared cache](REPRODUCE.md). The verifier rebuilds all Lean modules in an empty object directory, checks declarations and axioms against the saved logs and runs eight negative tests. For a quick check with only Python, `python3 verify.py --audit` reads the saved evidence. To regenerate the illustrations as well, follow [the full instructions](REPRODUCE.md).

The paper specifies exact real products. The programs use floating point and offer no numerical stability or finite-sample optimality guarantee. OpenAI Codex (GPT-6) contributed to the proofs, formalization, examples and documentation under the author's direction. Claude (Anthropic) formalized Theorems 1 and 3 and the first claim of Theorem 2 in Lean (the 77 modules of [full.txt](lean/full.txt), out of 92), working from written proofs by OpenAI Codex (GPT-6), which also wrote the remaining modules.
