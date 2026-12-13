# An Exact Sign Rule for a Weighted Sum of Restricted Partition Counts

Author: **Iliya Ravesh**.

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

## Verify the Lean lemmas

Install Git and [Elan](https://github.com/leanprover/elan). From the repository root, run:

```sh
lake update
lake exe cache get
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true MO486510.lean
```

The project pins Lean **4.33.1** and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. The reported Lean theorems depend only on `propext`, `Classical.choice`, and `Quot.sound`.

Run `pdflatex Manuscript.tex` twice with a TeX Live installation to build the PDF.

## AI assistance

OpenAI Codex developed the argument, formalized the multiplicity version of the sign theorem, and assisted in drafting the manuscript. The Lean 4 kernel checked the formalized lemmas.
