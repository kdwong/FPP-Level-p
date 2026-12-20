import ClassicalFPP.SectionFiveExchangeFibreTypes

/-! The two local exchange lists from actual coefficient occurrence. -/

noncomputable section
open LieAlgebra LieModule
open scoped TensorProduct DirectSum Matrix
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing
local notation "G" => (⨁ _ : Fin 2, LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)

private local instance fibreGroup (ν : Weight 2) :
    AddCommGroup (⨂[ℂ] i : Fin 2, Sym[ℂ]^(ν i) (ℂ × ℂ)) :=
  Module.addCommMonoidToAddCommGroup ℂ
private local instance fibreRing (ν : Weight 2) :
    LieRingModule G (⨂[ℂ] i : Fin 2, Sym[ℂ]^(ν i) (ℂ × ℂ)) :=
  LieRingModule.compLieHom _ (quaternionicSymmetricTensorLieAction ν)
private local instance fibreModule (ν : Weight 2) :
    LieModule ℂ G (⨂[ℂ] i : Fin 2, Sym[ℂ]^(ν i) (ℂ × ℂ)) :=
  LieModule.compLieHom _ (quaternionicSymmetricTensorLieAction ν)

variable {M : Type*} [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M] [Nontrivial M]
  [LieRingModule exchangeLie M] [LieModule ℂ exchangeLie M]
  [LieModule.IsIrreducible ℂ exchangeLie M]
private local instance independentRing : LieRingModule G M :=
  LieRingModule.compLieHom M (exchangeIndependentModuleAction M)
private local instance independentModule : LieModule ℂ G M :=
  LieModule.compLieHom M (exchangeIndependentModuleAction M)

/-- Given the total-degree and parity restrictions, actual occurrence of
Sym^0(C2) tensor Sym^l(C2) leaves precisely the two exchange highest rows.
The two unwanted rows are excluded by the preceding representation theorems. -/
theorem exchangeHighest_weight_zero_fibre_types
    (l : ℕ) (μ : Weight 2) (hdom : μ 1 ≤ μ 0)
    (hdegree : μ 0 + μ 1 ≤ l + 2) (hpar : (μ 0 + μ 1) % 2 = l % 2)
    (v : M) (hv : v ≠ 0)
    (hH : ∀ u z : ℂ, ⁅exchangeH u z, v⁆ = ((μ 0 : ℂ) * u + (μ 1 : ℂ) * z) • v)
    (hE₀ : ⁅exchangeE 0, v⁆ = 0) (hE₁ : ⁅exchangeE 1, v⁆ = 0)
    (f : (⨂[ℂ] i : Fin 2, Sym[ℂ]^(![0, l] i) (ℂ × ℂ)) →ₗ⁅ℂ,G⁆ M)
    (hf : f ≠ 0) :
    (μ 0 = l ∧ μ 1 = 0) ∨ (μ 0 = l + 1 ∧ μ 1 = 1) := by
  have hb := exchangeHighest_independent_fibre_bounds ![0, l] μ v hv hH hE₀ hE₁ f hf
  have hl : l ≤ μ 0 := by simpa using hb.1
  have hc : (μ 0 = l ∧ μ 1 = 0) ∨ (μ 0 = l + 1 ∧ μ 1 = 1) ∨
      (μ 0 = l + 2 ∧ μ 1 = 0) ∨ (μ 0 = l ∧ μ 1 = 2) := by omega
  rcases hc with h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact False.elim (hf (exchangeHighest_symmetric_fibre_hom_eq_zero
      (l + 2) l (by omega) v hv (by simpa only [h.1, h.2, Nat.cast_zero] using hH) hE₀ hE₁ f))
  · have hl₂ : 2 ≤ l := by omega
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, l = n + 2 := ⟨l - 2, by omega⟩
    have hH' (u z : ℂ) : ⁅exchangeH u z, v⁆ = (((n : ℂ) + 2) * u + 2 * z) • v := by
      simpa only [h.1, h.2, Nat.cast_add, Nat.cast_ofNat] using hH u z
    exact False.elim (hf (exchangeHighest_twoRow_fibre_hom_eq_zero n v hv hH' hE₀ hE₁ f))

/-- With total degree at most l+1, actual occurrence of Sym^1(C2) tensor
Sym^l(C2) leaves the two weight-one rows. The case l=0 is included. -/
theorem exchangeHighest_weight_one_fibre_types
    (l : ℕ) (μ : Weight 2) (hdegree : μ 0 + μ 1 ≤ l + 1)
    (v : M) (hv : v ≠ 0)
    (hH : ∀ u z : ℂ, ⁅exchangeH u z, v⁆ = ((μ 0 : ℂ) * u + (μ 1 : ℂ) * z) • v)
    (hE₀ : ⁅exchangeE 0, v⁆ = 0) (hE₁ : ⁅exchangeE 1, v⁆ = 0)
    (f : (⨂[ℂ] i : Fin 2, Sym[ℂ]^(![1, l] i) (ℂ × ℂ)) →ₗ⁅ℂ,G⁆ M)
    (hf : f ≠ 0) :
    (μ 0 = l ∧ μ 1 = 1) ∨ (μ 0 = l + 1 ∧ μ 1 = 0) := by
  have hb := exchangeHighest_independent_fibre_bounds ![1, l] μ v hv hH hE₀ hE₁ f hf
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hb
  omega

end ClassicalFPP.SectionFive
