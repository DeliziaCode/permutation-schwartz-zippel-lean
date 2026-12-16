module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Nat.Factorial.Basic

public section

/-!
# Advertised statement

Werby, "Low-degree polynomials on permutation matrices over every field: a
Schwartz–Zippel bound and its equality cases" (Hexagon note), Theorem A(a) for the space
`V_d(F)` of functions on `S_n` of the form `σ ↦ g(X_σ)` with `deg g ≤ d`.

Variables: `MvPolynomial (Fin n × Fin n) F` is the polynomial ring `F[x_{ij} : i, j ∈ [n]]`.
The permutation matrix `X_σ` of `σ : Equiv.Perm (Fin n)` is the assignment
`x_{ij} ↦ 1` if `σ i = j` and `x_{ij} ↦ 0` otherwise, as in the note.
-/

/-- Let `F` be a field and `0 ≤ d ≤ n`.  A polynomial `g` of total degree at most `d` in the
entries of an `n × n` matrix that is non-zero at some permutation matrix is non-zero at at
least `(n - d)!` permutation matrices.  (Over every field, of every characteristic.) -/
theorem PermSZ.perm_schwartz_zippel {F : Type*} [Field F] (n d : ℕ) (hd : d ≤ n)
    (g : MvPolynomial (Fin n × Fin n) F) (hg : g.totalDegree ≤ d)
    (h0 : ∃ σ₀ : Equiv.Perm (Fin n),
      MvPolynomial.eval (fun ij : Fin n × Fin n => if σ₀ ij.1 = ij.2 then (1 : F) else 0) g ≠ 0) :
    (n - d).factorial ≤ Nat.card {σ : Equiv.Perm (Fin n) //
      MvPolynomial.eval (fun ij : Fin n × Fin n => if σ ij.1 = ij.2 then (1 : F) else 0) g ≠ 0} := by
  sorry

/-- The bound is attained: for `d ≤ n` the monomial `x₀₀ x₁₁ ⋯ x_{d-1,d-1}` (degree `d`) is
non-zero at exactly `(n - d)!` permutation matrices.  So `(n - d)!` is the minimum distance of
the code of evaluations of polynomials of degree at most `d` on the permutation matrices. -/
theorem PermSZ.perm_schwartz_zippel_sharp {F : Type*} [Field F] (n d : ℕ) (hd : d ≤ n) :
    ∃ g : MvPolynomial (Fin n × Fin n) F, g.totalDegree ≤ d ∧
      Nat.card {σ : Equiv.Perm (Fin n) //
        MvPolynomial.eval (fun ij : Fin n × Fin n => if σ ij.1 = ij.2 then (1 : F) else 0) g
          ≠ 0} = (n - d).factorial := by
  sorry
