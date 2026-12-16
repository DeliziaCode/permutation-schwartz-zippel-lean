module

public import Mathlib

/-!
# Sharpness of the bound

For `d ≤ n` the monomial `x_{00} x_{11} ⋯ x_{d-1,d-1}` has degree `d` and is non-zero at
exactly `(n - d)!` permutation matrices (the permutations fixing `0, …, d-1`).  Together with
`PermSZ.perm_schwartz_zippel` the minimum is exactly `(n - d)!`.
-/

public section

open Finset Equiv Nat
open scoped Classical

namespace PermSZ

theorem sharp {F : Type*} [Field F] (n d : ℕ) (hd : d ≤ n) :
    ∃ g : MvPolynomial (Fin n × Fin n) F, g.totalDegree ≤ d ∧
      Nat.card {σ : Perm (Fin n) //
        MvPolynomial.eval (fun ij : Fin n × Fin n => if σ ij.1 = ij.2 then (1 : F) else 0) g
          ≠ 0} = (n - d).factorial := by
  set S : Finset (Fin n) := univ.filter fun i => i.val < d with hSdef
  have hS : S.card = d := by
    rw [hSdef, Fin.card_filter_val_lt]; omega
  refine ⟨∏ i ∈ S, MvPolynomial.X (i, i), ?_, ?_⟩
  · calc _ ≤ ∑ i ∈ S, (MvPolynomial.X (i, i) : MvPolynomial (Fin n × Fin n) F).totalDegree :=
          MvPolynomial.totalDegree_finsetProd _ _
      _ = d := by simp [MvPolynomial.totalDegree_X, hS]
  · have hev : ∀ σ : Perm (Fin n), MvPolynomial.eval
        (fun ij : Fin n × Fin n => if σ ij.1 = ij.2 then (1 : F) else 0)
        (∏ i ∈ S, MvPolynomial.X (i, i)) = if ∀ i ∈ S, σ i = i then 1 else 0 := by
      intro σ
      rw [map_prod]
      simp only [MvPolynomial.eval_X]
      rw [Finset.prod_boole]
      congr
    simp_rw [hev]
    have e1 : {σ : Perm (Fin n) // (if ∀ i ∈ S, σ i = i then (1 : F) else 0) ≠ 0} ≃
        {σ : Perm (Fin n) // ∀ a : Fin n, ¬ (¬ a.val < d) → σ a = a} :=
      Equiv.subtypeEquivRight fun σ => by simp [S]
    rw [Nat.card_congr e1, Nat.card_congr (Perm.subtypeEquivSubtypePerm (fun a : Fin n => ¬ a.val < d)).symm,
      Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_subtype]
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun a => a.val < d)
    rw [← hSdef, hS, Finset.card_univ, Fintype.card_fin] at this
    congr 1
    omega

end PermSZ
