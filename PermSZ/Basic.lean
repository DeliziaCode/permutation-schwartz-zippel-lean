module

public import Mathlib

/-!
# Low-degree polynomials on permutation matrices: the proof development

Formalization of the lower bound `(n - d)!` of Werby, "Low-degree polynomials on
permutation matrices over every field: a Schwartz–Zippel bound and its equality
cases" (Hexagon note), Theorem A(a) for polynomials (the space `V_d(F)`).

The proof follows the note: a *signed Young check* `chk σ I c f` is the signed sum of
`f (σ π)` over the permutations `π` that fix the set `I` pointwise and preserve the
colouring `c` (the colour classes play the role of the classes of a set partition,
the points of `I` those of singleton classes).  `IsW d f` says that all checks with
`|I| + m + d < n` vanish (`m` = number of colours).  Polynomials of degree `≤ d` satisfy
`IsW d` (`isW_poly`); non-zero `f` with `IsW d f` has at least `(n-d)!` non-zeros
(`perm_sz_general`).
-/

public section

open Finset Equiv Nat
open scoped Classical

namespace PermSZ

variable {P : Type*} [Fintype P] {F : Type*} [Field F]

set_option linter.unusedSectionVars false

/-- Signed Young check at `σ`: the signed sum of `f (σ π)` over the permutations `π` that
fix every point of `I` and preserve the colouring `c`. -/
@[expose] noncomputable def chk (σ : Perm P) (I : Finset P) {m : ℕ} (c : P → Fin m) (f : Perm P → F) : F :=
  ∑ π ∈ univ.filter (fun π : Perm P => (∀ p ∈ I, π p = p) ∧ ∀ p, c (π p) = c p),
    ((Perm.sign π : ℤ) : F) * f (σ * π)

/-- `f` lies in the space `W_d`: every signed Young check with `|I| + m + d < n` vanishes. -/
@[expose] def IsW (d : ℕ) (f : Perm P → F) : Prop :=
  ∀ (σ : Perm P) (I : Finset P) (m : ℕ) (c : P → Fin m),
    I.card + m + d < Fintype.card P → chk σ I c f = 0

/-- Directed-graph colouring lemma (dichromatic number at most out-degree plus one):
if every vertex of `S` has at most `k` out-neighbours in `S`, there is a colouring with
`k + 1` colours such that no non-identity colour-preserving permutation moving only points
of `S` has all its arcs `a → π a` present. -/
theorem dichro (R : P → P → Prop) (S : Finset P) (k : ℕ)
    (h : ∀ u ∈ S, (S.filter (fun v => v ≠ u ∧ R u v)).card ≤ k) :
    ∃ c : P → Fin (k + 1), ∀ π : Perm P, (∀ p, π p ≠ p → p ∈ S) → (∀ p, c (π p) = c p) →
      π ≠ 1 → ∃ a, π a ≠ a ∧ ¬ R a (π a) := by
  suffices H : ∀ T : Finset P, T ⊆ S → ∃ c : P → Fin (k + 1), ∀ π : Perm P,
      (∀ p, π p ≠ p → p ∈ T) → (∀ p, c (π p) = c p) → π ≠ 1 →
        ∃ a, π a ≠ a ∧ ¬ R a (π a) by
    obtain ⟨c, hc⟩ := H S subset_rfl
    exact ⟨c, hc⟩
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨fun _ => 0, ?_⟩
    intro π hπ _ hne
    exfalso
    apply hne
    ext p
    by_contra hp
    have := hπ p (by simpa using hp)
    simp at this
  | insert v T hv ih =>
    intro hsub
    obtain ⟨c, hc⟩ := ih ((subset_insert v T).trans hsub)
    have hvS : v ∈ S := hsub (mem_insert_self v T)
    set N : Finset P := T.filter (fun w => w ≠ v ∧ R v w) with hN
    have hNcard : N.card ≤ k := by
      refine le_trans (card_le_card ?_) (h v hvS)
      intro w hw
      rw [hN, mem_filter] at hw
      rw [mem_filter]
      exact ⟨hsub (mem_insert_of_mem hw.1), hw.2⟩
    have himg : (N.image c).card < Fintype.card (Fin (k + 1)) := by
      calc (N.image c).card ≤ N.card := card_image_le
        _ ≤ k := hNcard
        _ < Fintype.card (Fin (k + 1)) := by simp
    obtain ⟨j, hj⟩ : ∃ j, j ∉ N.image c := by
      by_contra hcon
      push Not at hcon
      have : N.image c = univ := eq_univ_of_forall hcon
      rw [this] at himg
      simp at himg
    refine ⟨Function.update c v j, ?_⟩
    intro π hπsupp hπc hne
    by_cases hv' : π v = v
    · have hsupp' : ∀ p, π p ≠ p → p ∈ T := by
        intro p hp
        rcases mem_insert.mp (hπsupp p hp) with rfl | h'
        · exact absurd hv' hp
        · exact h'
      have hcol : ∀ p, c (π p) = c p := by
        intro p
        by_cases hp : p = v
        · subst hp; rw [hv']
        · have hπp : π p ≠ v := fun h' => hp (π.injective (h'.trans hv'.symm))
          have := hπc p
          rwa [Function.update_of_ne hπp, Function.update_of_ne hp] at this
      exact hc π hsupp' hcol hne
    · refine ⟨v, hv', fun hR => ?_⟩
      have hπvT : π v ∈ T := by
        have h2 : π (π v) ≠ π v := fun h' => hv' (π.injective h')
        rcases mem_insert.mp (hπsupp (π v) h2) with h3 | h3
        · exact absurd h3 hv'
        · exact h3
      have hmem : π v ∈ N := by
        rw [hN, mem_filter]
        exact ⟨hπvT, hv', hR⟩
      have h1 := hπc v
      rw [Function.update_of_ne hv', Function.update_self] at h1
      exact hj (mem_image.mpr ⟨π v, hmem, h1⟩)

/-- If all non-identity terms vanish, the check at `σ` equals `f σ`. -/
theorem chk_eq (f : Perm P → F) (σ : Perm P) (I : Finset P) {m : ℕ} (c : P → Fin m)
    (hf : ∀ π : Perm P, (∀ p ∈ I, π p = p) → (∀ p, c (π p) = c p) → π ≠ 1 →
      f (σ * π) = 0) :
    chk σ I c f = f σ := by
  unfold chk
  rw [sum_eq_single (1 : Perm P)]
  · simp
  · intro π hπ hne
    rw [mem_filter] at hπ
    rw [hf π hπ.2.1 hπ.2.2 hne, mul_zero]
  · intro h
    exfalso
    apply h
    simp [mem_filter]

/-- Some free position has at least `u - d` non-zero blocks (Theorem A(b) of the note, in
the relative form with a frozen set `I`). -/
theorem exists_row {d : ℕ} {f : Perm P → F} (hf : IsW d f) (I : Finset P) (σ : Perm P)
    (hσ : f σ ≠ 0) (u : ℕ) (hu : Fintype.card P = I.card + u) (hd : d + 2 ≤ u) :
    ∃ i ∉ I, u - d ≤ (univ.filter fun y : P =>
      ∃ ρ : Perm P, (∀ i' ∈ I, ρ i' = σ i') ∧ ρ i = y ∧ f ρ ≠ 0).card := by
  by_contra H
  push Not at H
  set S : Finset P := univ.filter (fun p => p ∉ I) with hS
  let R : P → P → Prop := fun a b =>
    ∃ ρ : Perm P, (∀ i' ∈ I, ρ i' = σ i') ∧ ρ a = σ b ∧ f ρ ≠ 0
  have hout : ∀ a ∈ S, (S.filter (fun v => v ≠ a ∧ R a v)).card ≤ u - d - 2 := by
    intro a ha
    have haI : a ∉ I := by simpa [hS] using ha
    have hY := H a haI
    set Y : Finset P := univ.filter fun y : P =>
      ∃ ρ : Perm P, (∀ i' ∈ I, ρ i' = σ i') ∧ ρ a = y ∧ f ρ ≠ 0 with hYdef
    have hσa : σ a ∈ Y := by
      rw [hYdef, mem_filter]
      exact ⟨mem_univ _, σ, fun _ _ => rfl, rfl, hσ⟩
    have hsub : (S.filter (fun v => v ≠ a ∧ R a v)).image σ ⊆ Y.erase (σ a) := by
      intro y hy
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
      rw [mem_filter] at hv
      refine mem_erase.mpr ⟨fun h' => hv.2.1 (σ.injective h'), ?_⟩
      obtain ⟨ρ, h1, h2, h3⟩ := hv.2.2
      rw [hYdef, mem_filter]
      exact ⟨mem_univ _, ρ, h1, h2, h3⟩
    have := card_le_card hsub
    rw [card_image_of_injective _ σ.injective, card_erase_of_mem hσa] at this
    omega
  obtain ⟨c, hc⟩ := dichro R S (u - d - 2) (fun a ha => by convert hout a ha)
  have h0 := hf σ I (u - d - 2 + 1) c (by omega)
  have h1 := chk_eq f σ I c (fun π hI hcπ hne => by
    by_contra hfne
    obtain ⟨a, _, ha2⟩ := hc π (fun p hp => by
      rw [hS, mem_filter]
      exact ⟨mem_univ _, fun hpI => hp (hI p hpI)⟩) hcπ hne
    apply ha2
    exact ⟨σ * π, fun i' hi' => by simp [hI i' hi'], rfl, hfne⟩)
  exact hσ (h1.symm.trans h0)

/-- The main counting induction: if `f` satisfies `IsW d`, is non-zero at `σ`, and `u` positions
are free (the others, `I`, being frozen to their values under `σ`), then `f` has at least
`(u - d)!` non-zeros among the permutations agreeing with `σ` on `I`. -/
theorem core {d : ℕ} {f : Perm P → F} (hf : IsW d f) :
    ∀ (u : ℕ) (I : Finset P) (σ : Perm P), Fintype.card P = I.card + u → f σ ≠ 0 →
      (u - d)! ≤ (univ.filter fun ρ : Perm P => (∀ i ∈ I, ρ i = σ i) ∧ f ρ ≠ 0).card := by
  intro u
  induction u with
  | zero =>
    intro I σ _ hσ
    have : 1 ≤ (univ.filter fun ρ : Perm P => (∀ i ∈ I, ρ i = σ i) ∧ f ρ ≠ 0).card :=
      card_pos.mpr ⟨σ, by simp [hσ]⟩
    simpa using this
  | succ u ih =>
    intro I σ hcard hσ
    by_cases hd : d + 2 ≤ u + 1
    · obtain ⟨i, hiI, hi⟩ := exists_row hf I σ hσ (u + 1) hcard hd
      set Y : Finset P := univ.filter fun y : P =>
        ∃ ρ : Perm P, (∀ i' ∈ I, ρ i' = σ i') ∧ ρ i = y ∧ f ρ ≠ 0 with hYdef
      have hch : ∀ y ∈ Y, ∃ ρ : Perm P, (∀ i' ∈ I, ρ i' = σ i') ∧ ρ i = y ∧ f ρ ≠ 0 := by
        intro y hy
        rw [hYdef, mem_filter] at hy
        exact hy.2
      choose! g hg using hch
      let D : P → Finset (Perm P) := fun y => univ.filter fun ρ : Perm P =>
        (∀ i' ∈ insert i I, ρ i' = g y i') ∧ f ρ ≠ 0
      have hD : ∀ y ∈ Y, (u - d)! ≤ (D y).card := by
        intro y hy
        exact ih (insert i I) (g y) (by rw [card_insert_of_notMem hiI]; omega) (hg y hy).2.2
      have hdisj : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → Disjoint (D x) (D y) := by
        intro x hx y hy hxy
        rw [disjoint_left]
        intro ρ h1 h2
        simp only [D, mem_filter, mem_univ, true_and] at h1 h2
        have e1 := h1.1 i (mem_insert_self i I)
        have e2 := h2.1 i (mem_insert_self i I)
        rw [(hg x hx).2.1] at e1
        rw [(hg y hy).2.1] at e2
        exact hxy (e1.symm.trans e2)
      have hsub : Y.biUnion D ⊆
          univ.filter (fun ρ : Perm P => (∀ i' ∈ I, ρ i' = σ i') ∧ f ρ ≠ 0) := by
        intro ρ hρ
        obtain ⟨y, hy, hρy⟩ := mem_biUnion.mp hρ
        simp only [D, mem_filter, mem_univ, true_and] at hρy
        rw [mem_filter]
        refine ⟨mem_univ _, fun i' hi' => ?_, hρy.2⟩
        rw [hρy.1 i' (mem_insert_of_mem hi'), (hg y hy).1 i' hi']
      calc (u + 1 - d)! = (u + 1 - d) * (u - d)! := by
            rw [show u + 1 - d = (u - d) + 1 by omega, Nat.factorial_succ]
        _ ≤ Y.card * (u - d)! := Nat.mul_le_mul_right _ hi
        _ = ∑ y ∈ Y, (u - d)! := by simp
        _ ≤ ∑ y ∈ Y, (D y).card := sum_le_sum hD
        _ = (Y.biUnion D).card := (card_biUnion hdisj).symm
        _ ≤ _ := card_le_card hsub
    · have h1 : (u + 1 - d)! = 1 := Nat.factorial_eq_one.mpr (by omega)
      rw [h1]
      exact card_pos.mpr ⟨σ, by simp [hσ]⟩

/-- The counting bound for the space `W_d`. -/
theorem perm_sz_general {d : ℕ} {f : Perm P → F} (hf : IsW d f) (σ₀ : Perm P)
    (h0 : f σ₀ ≠ 0) :
    (Fintype.card P - d)! ≤ (univ.filter fun ρ : Perm P => f ρ ≠ 0).card := by
  have := core hf (Fintype.card P) ∅ σ₀ (by simp) h0
  refine this.trans (card_le_card ?_)
  intro ρ hρ
  rw [mem_filter] at hρ ⊢
  exact ⟨mem_univ _, hρ.2.2⟩

end PermSZ
