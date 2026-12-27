# An Exact Sign Rule for a Weighted Sum of Restricted Partition Counts

Author: **Iliya Ravesh**.

[Zenodo preprint (v1, 27 December 2026)](https://zenodo.org/records/25684666) · DOI [10.5281/zenodo.25684666](https://doi.org/10.5281/zenodo.25684666)

[Request for independent review](https://github.com/lefttosolve2/open-math-agents/issues/240832) · [Updated Lean proof](MO486510.lean#L543) · [Local axiom report](lean-build.log)

Let $p_{a,m}(u)$ count partitions of $u$ into at most $a$ positive parts, each at most $m$. Define

$$
D_m(t;a,b)=\sum_{u+v=t}(u-v)p_{a,m}(u)p_{b,m}(v).
$$

For positive integers $a,b,m,t$, the sign of $D_m(t;a,b)$ is the sign of $a-b$ when $\min(a,b)<t\le m(a+b)$, and is zero otherwise. The result gives the exact sign throughout the feasible range of [MathOverflow question 486510](https://mathoverflow.net/questions/486510). The earlier disproof in [Left to Solve PR 124266](https://github.com/lefttosolve2/open-math-agents/pull/124266) uses a sum with no admissible partition pairs.

- [Manuscript (PDF)](paper/MO486510.pdf) and [LaTeX source](Manuscript.tex)
- [Lean 4 companion proof](MO486510.lean) and [verification transcript](lean-build.log)

## Proof map

| Step | Where to read it |
| --- | --- |
| Symmetric unimodality of rank counts in a product of chains | Manuscript §2 and [rank-count lemmas](MO486510.lean#L29) |
| Nonnegative bias in each coordinate above the middle rank | Manuscript Lemma 2 and [`MO486510.coordinate_bias`](MO486510.lean#L107) |
| Cancellation of reflected ranks and a strict contribution | Manuscript §3 and [`MO486510.admissible_rank_sum_pos`](MO486510.lean#L145) |
| Grouping partition pairs and proving the exact sign rule | Manuscript Theorem 1 and §3, [`exact_sign`](MO486510.lean#L543) |

The Lean theorem [exact_sign](MO486510.lean#L543) covers all natural S, a and b with m positive. The code represents an ordered pair of partitions by its joint multiplicities cs and the left multiplicities xs. The right multiplicities are cs minus xs. See `groups_iff` and `allocations_iff`. The left size is mass xs, so the summand is twice that size minus S. The proof obtains strictness by a recursive identity for the score and cancellation in a reflected interval. The paper explains the equivalence with the convolution of separate partition counts. That equivalence is not a separate Lean theorem.

## A maximal monotone coupling

Section 4 constructs a permutation of pairs preserving their combined multiplicities. For $a>b$ the left vector contains its matched right vector coordinatewise. The matching disagrees exactly when the left partition has more than $b$ parts. For uniform pairs in a nonempty feasible set, this gives the total variation distance between the two multiplicity laws as $1-N_{b,b}(t)/N_{a,b}(t)$, where $N$ counts ordered pairs at fixed $m$.

The weak stochastic comparison also follows from discrete Efron monotonicity. The manuscript credits the [positive-weight observation](https://github.com/lefttosolve2/open-math-agents/issues/240832#issuecomment-7563279064) and discusses the classical symmetric chain construction. See the [full verification log](verification.log) and the [formal statement of Theorem 3](OrderedCoupling.lean#L118).

- `TV.mem_pairs` identifies the finite sample with pairs of multiplicity vectors of the prescribed lengths, total mass and caps.
- `TV.maximal` proves that the largest absolute difference of the two event probabilities is exactly the stated rational number, and gives an attaining mismatch rate.
- `TV.invol`, `TV.closed` and `TV.same_right` verify a simpler permutation that swaps the partitions when both have at most $b$ parts and fixes every other pair. This suffices for maximal agreement. It need not preserve coordinatewise order.
- `TV.optimal` gives the lower bound for every deterministic reassignment with the same right marginal on the uniform sample. `TV.agreement_rate` transfers the formula to any matching satisfying the paper's agreement criterion. The argument for arbitrary randomized couplings is given on paper.
- [ChainMatching.lean](ChainMatching.lean) records rectangle layers recursively. `find_rank` constructs the point at a prescribed chain rank and `ordered` proves monotonicity and uniqueness.
- [OrderedCoupling.lean](OrderedCoupling.lean) proves `TV.ordered_coupling`. One permutation of the finite sample preserves combined multiplicities, dominates the matched right vector coordinatewise, realizes the exact strictness range and attains the mismatch rate of Theorem 4.

Run `python3 check_matching.py` with assertions enabled to check the permutation, order, strict range and total variation formula on 91,775 pairs for $1\le b<a\le 5$ and $1\le m\le 5$.

## Verify the Lean theorems

Install Git and [Elan](https://github.com/leanprover/elan). From the repository root, run:

```sh
lake update
lake exe cache get
lake env bash verify.sh
```

The project pins Lean **4.33.1** and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. The reported Lean theorems depend only on `propext`, `Classical.choice`, and `Quot.sound`.

Run `pdflatex Manuscript.tex` twice with a TeX Live installation to build the PDF.

## AI assistance

OpenAI Codex developed the argument, formalized the sign theorem in multiplicity coordinates, the ordered matching and the finite total variation calculation, and assisted in drafting the manuscript. The Lean 4 kernel checked the formalized lemmas.

