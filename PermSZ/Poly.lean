module

public import PermSZ.Basic

/-!
# Polynomials of degree at most `d` satisfy the Young checks

Lemma `isW_indicator` (Lemma 2.2 of the note, `V_d ⊆ W_d`, in the frozen-set form):
the indicator of a set of at most `d` conditions `ρ i = j` has all signed Young checks
with `|I| + m + d < n` equal to zero, by a sign-reversing involution.
`isW_poly` transfers this to every polynomial of total degree at most `d` in the matrix entries.
-/

public section

open Finset Equiv Nat
open scoped Classical

namespace PermSZ

variable {P : Type*} [Fintype P] {F : Type*} [Field F]

set_option linter.unusedSectionVars false

/-- The indicator of at most `d` conditions `ρ i = j` satisfies `IsW d`. -/
theorem isW_indicator (d : ℕ) (T : Finset (P × P)) (hT : T.card ≤ d) :
    IsW d (fun ρ : Perm P => if ∀ t ∈ T, ρ t.1 = t.2 then (1 : F) else 0) := by
  intro σ I m c hcard
  unfold chk
  set Fr : Finset P := univ.filter fun p => p ∉ I ∧ p ∉ T.image Prod.fst with hFr
  have hFrcard : m < Fr.card := by
    have h1 : (univ : Finset P).card ≤ Fr.card + (I ∪ T.image Prod.fst).card := by
      calc (univ : Finset P).card ≤ (Fr ∪ (I ∪ T.image Prod.fst)).card := by
            apply card_le_card
            intro p _
            by_cases h1 : p ∈ I
            · exact mem_union_right _ (mem_union_left _ h1)
            · by_cases h2 : p ∈ T.image Prod.fst
              · exact mem_union_right _ (mem_union_right _ h2)
              · exact mem_union_left _ (by rw [hFr, mem_filter]; exact ⟨mem_univ _, h1, h2⟩)
        _ ≤ _ := card_union_le _ _
    have h2 : (I ∪ T.image Prod.fst).card ≤ I.card + d :=
      (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans hT) _)
    rw [Finset.card_univ] at h1
    omega
  obtain ⟨a, ha, b, hb, hab, hcab⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Fr) (t := (univ : Finset (Fin m))) (f := c) (by simpa using hFrcard)
    (fun _ _ => mem_univ _)
  rw [hFr, mem_filter] at ha hb
  have hswap : ∀ p, p ≠ a → p ≠ b → swap a b p = p :=
    fun p h1 h2 => swap_apply_of_ne_of_ne h1 h2
  have hfst : ∀ t ∈ T, t.1 ≠ a ∧ t.1 ≠ b := by
    intro t ht
    refine ⟨fun h => ha.2.2 ?_, fun h => hb.2.2 ?_⟩
    · rw [← h]; exact mem_image_of_mem _ ht
    · rw [← h]; exact mem_image_of_mem _ ht
  have hind : ∀ π : Perm P, (∀ t ∈ T, (σ * (π * swap a b)) t.1 = t.2) ↔
      (∀ t ∈ T, (σ * π) t.1 = t.2) := by
    intro π
    refine forall₂_congr fun t ht => ?_
    have := swap_apply_of_ne_of_ne (hfst t ht).1 (hfst t ht).2
    simp [Perm.mul_apply, this]
  refine sum_involution (fun π _ => π * swap a b) ?_ ?_ ?_ ?_
  · intro π _
    simp only [Perm.sign_mul, Perm.sign_swap hab]
    simp only [hind]
    split_ifs <;> simp
  · intro π _ _ h
    have : swap a b = 1 := by
      have h' : π * swap a b = π * 1 := by rw [mul_one]; exact h
      exact mul_left_cancel h'
    have h3 : b = a := by simpa using congrArg (fun g : Perm P => g a) this
    exact hab h3.symm
  · intro π hπ
    rw [mem_filter] at hπ ⊢
    refine ⟨mem_univ _, fun p hp => ?_, fun p => ?_⟩
    · have hpa : p ≠ a := fun h => ha.2.1 (h ▸ hp)
      have hpb : p ≠ b := fun h => hb.2.1 (h ▸ hp)
      simp [Perm.mul_apply, hswap p hpa hpb, hπ.2.1 p hp]
    · simp only [Perm.mul_apply]
      rw [hπ.2.2]
      by_cases hpa : p = a
      · subst hpa; simp [hcab]
      · by_cases hpb : p = b
        · subst hpb; simp [hcab]
        · rw [swap_apply_of_ne_of_ne hpa hpb]
  · intro π _
    simp [mul_assoc]

/-- The set of functions satisfying the Young checks is a linear subspace. -/
@[expose] def WSpace (d : ℕ) : Submodule F (Perm P → F) where
  carrier := {f | IsW d f}
  zero_mem' := by
    change IsW d 0
    intro σ I m c _
    simp [chk]
  add_mem' := by
    intro f g hf hg
    have hf : IsW d f := hf
    have hg : IsW d g := hg
    change IsW d (f + g)
    intro σ I m c h
    have h1 := hf σ I m c h
    have h2 := hg σ I m c h
    unfold chk at h1 h2 ⊢
    simp only [Pi.add_apply, mul_add, sum_add_distrib, h1, h2, add_zero]
  smul_mem' := by
    intro a f hf
    have hf : IsW d f := hf
    change IsW d (a • f)
    intro σ I m c h
    have h1 := hf σ I m c h
    unfold chk at h1 ⊢
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show (∑ π ∈ univ.filter (fun π : Perm P => (∀ p ∈ I, π p = p) ∧ ∀ p, c (π p) = c p),
        ((Perm.sign π : ℤ) : F) * (a * f (σ * π))) = a * ∑ π ∈ univ.filter
          (fun π : Perm P => (∀ p ∈ I, π p = p) ∧ ∀ p, c (π p) = c p),
            ((Perm.sign π : ℤ) : F) * f (σ * π) from by
      rw [mul_sum]; exact sum_congr rfl fun π _ => by ring, h1, mul_zero]

/-- Every polynomial of total degree at most `d` in the matrix entries gives a function on the
permutations (by evaluation at the permutation matrix) satisfying `IsW d`. -/
theorem isW_poly {d : ℕ} (g : MvPolynomial (P × P) F) (hg : g.totalDegree ≤ d) :
    IsW d (fun ρ : Perm P =>
      MvPolynomial.eval (fun ij : P × P => if ρ ij.1 = ij.2 then (1 : F) else 0) g) := by
  have key : (fun ρ : Perm P =>
      MvPolynomial.eval (fun ij : P × P => if ρ ij.1 = ij.2 then (1 : F) else 0) g) =
      ∑ s ∈ g.support, g.coeff s •
        (fun ρ : Perm P => if ∀ t ∈ s.support, ρ t.1 = t.2 then (1 : F) else 0) := by
    funext ρ
    rw [MvPolynomial.eval_eq]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine sum_congr rfl fun s hs => ?_
    congr 1
    have e : ∏ i ∈ s.support, (if ρ i.1 = i.2 then (1 : F) else 0) ^ s i =
        ∏ i ∈ s.support, (if ρ i.1 = i.2 then (1 : F) else 0) := by
      refine prod_congr rfl fun i hi => ?_
      have hne : s i ≠ 0 := Finsupp.mem_support_iff.mp hi
      split_ifs <;> simp [hne]
    rw [e, Finset.prod_boole]
    congr
  have hW : (fun ρ : Perm P =>
      MvPolynomial.eval (fun ij : P × P => if ρ ij.1 = ij.2 then (1 : F) else 0) g) ∈
      WSpace (P := P) (F := F) d := by
    rw [key]
    refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ ?_
    refine isW_indicator d s.support ?_
    have h1 := MvPolynomial.le_totalDegree hs
    have h2 : s.support.card ≤ s.sum fun _ e => e := by
      calc s.support.card = ∑ _i ∈ s.support, 1 := by simp
        _ ≤ ∑ i ∈ s.support, s i :=
          sum_le_sum fun i hi => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
        _ = _ := rfl
    exact h2.trans (h1.trans hg)
  exact hW

end PermSZ
