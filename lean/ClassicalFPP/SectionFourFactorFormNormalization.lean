import ClassicalFPP.SectionFourLemma42Theorem
import ClassicalFPP.SectionFourProductBasePositivity

/-! Reciprocal normalization of the two Hermitian factor forms. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate

set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private local instance (m : ℕ) :
    IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin m) ℝ) := isKilling_sp
private local instance (m : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin m) ℝ) :=
  isKilling_complexification

variable {m p q : ℕ} {c : Fin m → ℝ} {e : Fin m ≃ Fin p ⊕ Fin q}
  {hsep : ∀ (i : Fin p) (j : Fin q), c (e.symm (.inl i)) ≠ c (e.symm (.inr j))}
  {Γ : PairConjugation (originalGradedLeviPair m c)}
  {M : Representations.{0} (originalGradedLeviPair m c)}

/-- Reciprocal rescaling changes the factor forms and preserves the
given form on the full Levi module and its specified tensor isomorphism. -/
def LeviTensorFactors.realScale (S : LeviTensorFactors c e hsep Γ M)
    (r : ℝ) (hr : r ≠ 0) : LeviTensorFactors c e hsep Γ M :=
  { S with
    HY := pairFormRealScale S.HY r
    HW := pairFormRealScale S.HW r⁻¹
    HY_ne_zero := pairFormRealScale_ne_zero S.HY hr S.HY_ne_zero
    HW_ne_zero := pairFormRealScale_ne_zero S.HW (inv_ne_zero hr) S.HW_ne_zero
    E_form := fun y y' w w' ↦ (S.E_form y y' w w').trans
      (pairFormRealScale_reciprocal_product S.HY S.HW hr y y' w w').symm }

@[simp] theorem LeviTensorFactors.realScale_HY_toForm
    (S : LeviTensorFactors c e hsep Γ M) (r : ℝ) (hr : r ≠ 0) :
    (S.realScale r hr).HY.toForm = (r : ℂ) • S.HY.toForm := rfl

@[simp] theorem LeviTensorFactors.realScale_HW_toForm
    (S : LeviTensorFactors c e hsep Γ M) (r : ℝ) (hr : r ≠ 0) :
    (S.realScale r hr).HW.toForm = ((r⁻¹ : ℝ) : ℂ) • S.HW.toForm := rfl

/-- The sign determined by a fixed nonisotropic vector in the second factor
works simultaneously for every subspace of the first factor whose product
with the second is contained in a positive subspace. -/
theorem tensorFactor_common_positive_sign
    {U W V : Type} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]
    (E : U ⊗[ℂ] W →ₗ[ℂ] V) (hE : Function.Injective E)
    (BY : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ) (BW : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ)
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hform : ∀ u w, B (E (u ⊗ₜ[ℂ] w)) (E (u ⊗ₜ[ℂ] w)) = BY u u * BW w w)
    (α : ℝ) (hα : α ≠ 0) (hBW : ((α : ℂ) • BW).IsSymm)
    (T : Submodule ℂ W) (w : W) (hw : w ∈ T) (hnw : BW w w ≠ 0) :
    ∃ ε : ℝ, ε ≠ 0 ∧ (ε = 1 ∨ ε = -1) ∧
      ∀ (S : Submodule ℂ U) (R : Submodule ℂ V),
        (∀ u ∈ S, ∀ v ∈ T, E (u ⊗ₜ[ℂ] v) ∈ R) →
        (∀ x ∈ R, x ≠ 0 → 0 < (((α : ℂ) • B) x x).re) →
        ∀ u ∈ S, u ≠ 0 → 0 < (((ε : ℂ) • BY) u u).re := by
  let D := (α : ℂ) • BW
  have hn : D w w ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hα) hnw
  have him : (D w w).im = 0 := Complex.conj_eq_iff_im.mp (hBW.eq w w)
  have hr : (D w w).re ≠ 0 := fun h ↦ hn (Complex.ext h him)
  obtain ⟨ε, hε, hs, hp⟩ : ∃ ε : ℝ, ε ≠ 0 ∧ (ε = 1 ∨ ε = -1) ∧ 0 < ε * (D w w).re := by
    rcases lt_or_gt_of_ne hr with h | h
    · exact ⟨-1, neg_ne_zero.mpr one_ne_zero, Or.inr rfl, by simpa using neg_pos.mpr h⟩
    · exact ⟨1, one_ne_zero, Or.inl rfl, by simpa using h⟩
  refine ⟨ε, hε, hs, fun S R hmem hpos ↦
    tensorFactor_positive_of_spectator_sign E hE BY D ((α : ℂ) • B) hBW ?_
      S T R hmem hpos w hw ε hp⟩
  intro u v
  exact (congrArg (fun z : ℂ ↦ (α : ℂ) * z) (hform u v)).trans (mul_left_comm _ _ _)

end ClassicalFPP.SectionFour
