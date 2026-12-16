module

public import PermSZ

public section

/-!
# Proved solution

The statement of `Challenge.lean`, proved from the development in `PermSZ/`
(`PermSZ.Basic`: signed Young checks, the colouring lemma and the counting induction;
`PermSZ.Poly`: polynomials of degree at most `d` satisfy the checks).
-/

theorem PermSZ.perm_schwartz_zippel {F : Type*} [Field F] (n d : ℕ) (hd : d ≤ n)
    (g : MvPolynomial (Fin n × Fin n) F) (hg : g.totalDegree ≤ d)
    (h0 : ∃ σ₀ : Equiv.Perm (Fin n),
      MvPolynomial.eval (fun ij : Fin n × Fin n => if σ₀ ij.1 = ij.2 then (1 : F) else 0) g ≠ 0) :
    (n - d).factorial ≤ Nat.card {σ : Equiv.Perm (Fin n) //
      MvPolynomial.eval (fun ij : Fin n × Fin n => if σ ij.1 = ij.2 then (1 : F) else 0) g ≠ 0} := by
  classical
  obtain ⟨σ₀, h0⟩ := h0
  have hW := PermSZ.isW_poly (P := Fin n) (F := F) g hg
  have h0' : MvPolynomial.eval
      (fun ij : Fin n × Fin n => if σ₀ ij.1 = ij.2 then (1 : F) else 0) g ≠ 0 := h0
  have key := PermSZ.perm_sz_general hW σ₀ (by convert h0')
  rw [Fintype.card_fin] at key
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  convert key

theorem PermSZ.perm_schwartz_zippel_sharp {F : Type*} [Field F] (n d : ℕ) (hd : d ≤ n) :
    ∃ g : MvPolynomial (Fin n × Fin n) F, g.totalDegree ≤ d ∧
      Nat.card {σ : Equiv.Perm (Fin n) //
        MvPolynomial.eval (fun ij : Fin n × Fin n => if σ ij.1 = ij.2 then (1 : F) else 0) g
          ≠ 0} = (n - d).factorial :=
  PermSZ.sharp n d hd
