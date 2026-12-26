# Green's open problems in Lean 4

[![Lean and Palomar](https://github.com/nakanoh/green-open-problems-lean/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/nakanoh/green-open-problems-lean/actions/workflows/ci.yml)

Each problem has its own Lake project. The shared [Apache-2.0 license](LICENSE) covers the repository.

## Problem 50 · The polynomial Bogolyubov conjecture for downsets

[The Lean proof](green50/Solution.lean) formalizes a known special case of [Ben Green's Problem 50](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=25). The unrestricted conjecture remains outside the scope of this repository.

Let $A$ be a nonempty subset of $\mathbb F_2^n$ of density $\alpha = |A|/2^n$. Assume that zeroing any selection of coordinates of a vector in $A$ leaves it in $A$. Then $3A$ contains a linear subspace $W$ with

$$
\dim W \ge n - \frac{3}{2}\log_2(1/\alpha).
$$

The proof constructs a coordinate subspace. Since $0 \in A$, seven zero summands put the same subspace inside $10A$.

| Lean declaration | Result |
| --- | --- |
| `Green50.IsDownset` | Closure under taking subsets of supports |
| `Green50.DownsetProof.triple_bound` | A product bound for three downsets |
| `Green50.green_50.variants.downset_three` | Three summands and the explicit constant $3/2$ |
| `Green50.green_50.variants.downset` | The [formal-conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/b6fe7d859c0423d83266ac31f855021101e0bb55/FormalConjectures/GreensOpenProblems/50.lean) with the downset hypothesis |

### Proof idea

If every triple from downsets $A,B,D$ has at least $t$ common zero coordinates, induction on the number of coordinates gives $4^t |A||B||D| \le 8^n$. Apply this with all three families equal and minimize $t$. The union of the three supports has size $n-t$. Assign each coordinate in this union to the first support that contains it. Downward closure then gives a representation of every vector supported on the union as a sum of three elements of $A$.

### Reproduce the checks

The [green50](green50/) project pins Lean and Mathlib to v4.36.0. From the repository root, use Elan to run the following commands.

```sh
cd green50
lake exe cache get
lake build Challenge Solution
lake env lean -DwarningAsError=true Solution.lean
lake env leanchecker -v Solution
```

On Linux with Python 3 and bubblewrap installed and user namespaces available, run `bash verify.sh` in the same directory. This runs Lake Comparator with Lean, NanoDa and con-ron, following the [Palomar template](https://github.com/PalomarRegistry/PalomarTemplate). The script adds the external checker paths to a temporary configuration only.

### Palomar project

Use project path `green50` within the repository at the chosen commit. The [independent statements](green50/Challenge.lean) contain two intentional proof holes. Both modules define `Green50.IsDownset` in full, so the predicate is checked and is not a definition hole. The [solution](green50/Solution.lean) has no `sorry` or `native_decide`. Each theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

- [Comparator configuration](green50/comparator.json) names the three-summand and ten-summand theorems.
- [Formalization metadata](green50/formalization.yaml) describes sources, the exact scope, AI involvement and review status.

### Sources and scope

- Ben Green and Terence Tao, [Freiman's theorem in finite fields via extremal set theory](https://arxiv.org/abs/math/0703668), *Combinatorics, Probability and Computing* 18 (2009), 335–355. See Lemma 2.11, Proposition 3.2 and especially the [remarks at the end of Section 4](https://arxiv.org/pdf/math/0703668#page=14).
- Peter Frankl, [The shifting technique in extremal set theory](https://www.renyi.hu/~pfrankl/1987-4.pdf#page=18), *Surveys in Combinatorics 1987*, Corollary 8.4.

The coordinate induction formalized here gives a slightly weaker numerical constant than the bound of Green and Tao. This Lean formalization was developed with OpenAI ChatGPT (Codex) assistance. No claim of mathematical novelty or priority in formalization is made.
