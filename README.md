# A bound for the residue in the `3x + 1` problem

Lean 4 proofs, with Mathlib, about Eric Roosendaal's *residue*. Let `T(n) = n/2` for even `n` and `3n + 1` for odd
`n`. If the orbit of `N ≥ 1` reaches `1`, let `O(N)` and `E(N)` be the numbers of odd and of even terms before the
first `1`, and

> `Res(N) = 2^E(N) / (3^O(N) · N)`.

[Roosendaal](http://www.ericr.nl/wondrous/index.html) conjectures that `Res(N) ≤ Res(993) = 1.2531…` (strong) and
that `Res` is bounded (weak). **Neither is proved here.** The strong conjecture is open.

> **Earlier proofs of stronger results.** The bound `Res(N) < 2` was already proved in Lean for *every* `N` whose orbit
> reaches `1`, in [wrc-lean](https://github.com/antidepersonalizationer/wrc-lean) (September 2026). It contains
> `residue_lt_two` below, and it settles the weak conjecture. We found it after publishing this repository.
> See [Earlier work](#earlier-work).

> **Theorem.** Let `N ≥ 1` be a number whose orbit reaches `1`, and let `K` be the number of odd terms `≥ 65536`
> before the first `1`. Then `Res(N) ≤ Res(993) · e^(1/65535) · (1 + K/21845)^(1/9)`.
> In particular, `1 ≤ Res(N) < 2` whenever `O(N) ≤ 1 445 000`.

`1 ≤ Res(N) < 2` says that `3^O·N ≤ 2^E < 2·3^O·N`: the number of halvings is determined by `N` and by the number of
odd terms.

In the table, `N ≥ 1` is a number whose orbit reaches `1`; the first row proves that it does.

| Result | Lean name |
|---|---|
| Every `N` with `1 ≤ N < 65536` reaches `1` and has `Res(N) ≤ Res(993)` | `CollatzResidue.residue_le_993` |
| Let `M ≥ 3`. If `Res(m) ≤ R` for all `1 ≤ m < M` whose orbit reaches `1`, then `Res(N) ≤ R · e^(1/(M−1)) · (1 + 3K/(M−1))^(1/9)`, with `K` the number of odd terms `≥ M` | `CollatzResidue.residue_le_of_bound` |
| The explicit bound of the theorem | `CollatzResidue.residue_le` |
| `1 ≤ Res(N) < 2` if `O(N) ≤ 1 445 000` | `CollatzResidue.residue_lt_two` |
| `3^O·N ≤ 2^E < 2·3^O·N` if `O(N) ≤ 1 445 000` | `CollatzResidue.two_pow_evens_bounds` |

The statements and definitions are in [`Challenge.lean`](Challenge.lean); [`Solution.lean`](Solution.lean) imports the
proofs. No `sorry`, no `native_decide`; the results depend only on `propext`, `Classical.choice` and `Quot.sound`.

## The proof

1. **Product formula** (`Main.lean`, `res_eq`). `Res(N)` is the product of `1 + 1/(3a)` over the odd terms `a ≠ 1` of
   the orbit. This identity is on Roosendaal's page.
2. **Cut at the first term below `M`**, for `M ≥ 3` (`Lemma.lean`, `residue_bound`). From there on the product is the residue of a
   number below `M`, hence at most `R`.
3. **The terms before the cut** are distinct, odd and at least `M`, and at most one of them is a multiple of `3`,
   because `3x + 1` never is. That one contributes at most `e^(1/(3M))`.
4. **The others** are distinct numbers coprime to `6`, so the `j`-th smallest is at least `M − 1 + 3j`, and
   `∏ (1 + 1/(3a_j)) ≤ exp(1/(3(M−1)) + (1/9)·log(1 + 3K/(M−1)))`. This is where the exponent `1/9` comes from.
5. **The finite part** (`Check.lean`, `Part0.lean` to `Part7.lean`, `Table.lean`). For each odd `m < 65536` the
   kernel follows the orbit and compares two integers, `2^E · 3^32 · 993 ≤ 3^O · m · 2^61`, by `decide +kernel`.
   `go_sound` proves that this computation means what it should; even numbers follow by halving.
6. **The constant.** `Res(N) ≥ 2` would need `(2/Res(993))^9 ≤ e^(9/65535)·(1 + K/21845)`, which fails for
   `K ≤ 1 445 000`.

## Earlier work

- **E. Roosendaal**, *On the 3x + 1 problem*: the residue, both conjectures, and the computation of the residue of
  [every number up to 2³²](http://www.ericr.nl/wondrous/residues.html). See also OEIS
  [A127789](https://oeis.org/A127789) and [A304174](https://oeis.org/A304174).
- **Y. Luo**, *Iteration Steps of 3x+1 Problem*, [arXiv:2506.23070](https://arxiv.org/abs/2506.23070) (preprint):
  `Res(N) < O(N)^(1/9)` if `O(N) ≥ 20`, hence `Res(N) < 2` if `O(N) ≤ 512`, assuming the `3x + 1` conjecture. The idea
  of using that the terms are odd, distinct and not multiples of `3`, and so the exponent `1/9`, is in that paper.

- **[wrc-lean](https://github.com/antidepersonalizationer/wrc-lean)** (Lean 4, 23 September 2026): `Res(N) < 2` for every
  `N` whose orbit reaches `1`, and `Res(N) < 63/50` for `N ≤ 2²⁶`.
- **B. Nikzad, K. Frinkle and F. Bagherzadeh**, *On Bounds for Reciprocal Sums and Residues in Collatz Orbits, and
  Their Consequences*, [hexagon:2611.00033](https://hexagonmath.org/abs/2611.00033) (preprint, November 2026):
  `Res(N) < 4/3` for every `N` whose orbit reaches `1`, taking two of Roosendaal's computed records as inputs.
- **E. Bauberg**, *The Collatz residue is bounded*, [EB_Mathematics](https://github.com/eranbx/EB_Mathematics) (Lean 4,
  8 December 2026): the weak conjecture, with a constant of about `10^278` and no computed records.

We have read the statements of the last three, but we have not checked or built their proofs. An earlier version of this
page said that the weak conjecture was open and that we had found no earlier formalization. Both were wrong.

What is left here is the cut at `M`, which turns a finite check into a bound for every `N`, and the explicit bound in
terms of `K`. That bound is below `4/3` for `K ≤ 16 326`; for larger `K` the results above are stronger.

`residue_le_of_bound` can be used with larger checks. With Roosendaal's computation (`M = 2³²`), which is not verified
in Lean, it would give `Res(N) < 2` for up to about `9.4 · 10¹⁰` odd terms.

## Build

```sh
lake exe cache get
lake build
```

Lean and Mathlib 4.35.0.

## Licence

Apache License 2.0, see [`LICENSE`](LICENSE).
