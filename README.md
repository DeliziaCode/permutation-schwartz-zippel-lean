# permutation-schwartz-zippel-lean

A Lean 4 + Mathlib formalization of a Schwartz–Zippel-type bound on permutation matrices, over every field.

**Formalized statement.** Let `F` be a field, `n` a natural number and `d ≤ n`. Let `g` be a polynomial in the
`n²` variables `x_ij` (`i, j ∈ Fin n`) over `F` of total degree at most `d`. If `g` is non-zero at some
permutation matrix, then `g` is non-zero at at least `(n − d)!` permutation matrices. The bound is sharp: for
`d ≤ n` the monomial `x_00 x_11 ⋯ x_{d−1,d−1}` has degree `d` and is non-zero at exactly `(n − d)!` permutation
matrices. Together: the code of evaluations of polynomials of degree at most `d` on the `n!` permutation matrices
has minimum distance exactly `(n − d)!` over every field, of every characteristic.

The two statements are in `Challenge.lean`:

* `PermSZ.perm_schwartz_zippel`
* `PermSZ.perm_schwartz_zippel_sharp`

Here the permutation matrix of `σ : Equiv.Perm (Fin n)` is the assignment `x_ij ↦ 1` if `σ i = j` and `x_ij ↦ 0`
otherwise, and "non-zero at `σ`" means `MvPolynomial.eval` of that assignment is non-zero.

**Source.** Theorem A(a) (for polynomial functions) and the Corollary of T. Werby, *Low-degree polynomials on
permutation matrices over every field: a Schwartz–Zippel bound and its equality cases*, Hexagon 2612.01574.
The bound is a case of Theorem 4.6 of Liebler and Zimmermann, *Combinatorics and representations of finite groups*
(1995); the note gives a proof that avoids their Lemma 4.5, and this formalization follows the note's proof.

**Proof idea (as formalized).** Signed sums over Young subgroups give linear "checks" that every polynomial
function of degree at most `d` satisfies (`PermSZ/Poly.lean`, by a sign-reversing involution). A colouring lemma for
digraphs in which every vertex has at most `k` out-neighbours (`PermSZ/Basic.lean`) and an induction on `n` then give
the count (`PermSZ/Basic.lean`). Sharpness is in `PermSZ/Sharp.lean`. The proof is characteristic-free.

**Not formalized as stated results:** Theorem A(b) of the note (its relative form is the step `exists_row` inside the proof), the equality cases of the bound (they use the directed Brooks theorem, which is not in Mathlib),
the Young-coset generalization, the orbit corollary, and the comparison with Liebler–Zimmermann.

## Layout

| File | Content |
|---|---|
| `Challenge.lean` | the two statements, each with `sorry` (the Palomar convention) |
| `Solution.lean` | the same two statements, proved from `PermSZ/` |
| `PermSZ/Basic.lean` | signed Young checks, the colouring lemma, the counting induction |
| `PermSZ/Poly.lean` | polynomials of degree `≤ d` satisfy the checks |
| `PermSZ/Sharp.lean` | sharpness |
| `comparator.json`, `formalization.yaml` | metadata for the Palomar registry |

## Build

Lean `v4.36.0` and Mathlib `v4.36.0` (see `lean-toolchain` and `lake-manifest.json`).

```
lake exe cache get   # optional: fetch the Mathlib build cache
lake build
```

`lake build` builds `PermSZ`, `Challenge` and `Solution`; `Challenge` reports the two expected `sorry` warnings.

## Checks (December 2026)

* `lake build` exits 0.
* `#print axioms` for both theorems of `Solution.lean` lists only `propext`, `Classical.choice`, `Quot.sound`.
  No `sorry`, `axiom` or `native_decide` occurs in `PermSZ/` or `Solution.lean`.
* The Challenge and Solution statements print identically under `pp.all`.
* The registry's comparator (`lake comparator`, with the NanoDa and con-ron replayers) accepted `Solution` against
  `Challenge`.

## Review status and AI use

The Lean statements and proofs were written by an AI agent (Claude Sonnet 5.5, through Claude Code) from the note's
proof. The note itself was produced with AI assistance, as disclosed there. The statement in `Challenge.lean` was
compared by hand with the note's Theorem A(a) by the same agent; no independent human review of the Lean code has
been done. See the `automation` and `review` fields of `formalization.yaml`.

## License

Apache-2.0, see `LICENSE`.
