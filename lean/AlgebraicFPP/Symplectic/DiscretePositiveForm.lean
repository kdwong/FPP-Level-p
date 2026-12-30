import AlgebraicFPP.Symplectic.RealFibreForm

/-! Positive forms for the discrete inducing coefficients of Section 4. -/
noncomputable section

open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option maxRecDepth 3000

namespace ClassicalFPP.SectionFour
open OrdinaryInduction RealPlane
open Langlands.HarishChandra
attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {n : ℕ}
local notation "Ax" => Fin n ⊕ Fin n
local notation "w" => splitDiagonalWeights (R := ℝ) («I» := Fin n)
local notation:max "B" a:arg => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a)
local notation:max "r" a:arg => lemma47SplitCompactComplexRestriction a
local notation:max "l" a:arg => lemma47OriginalSplitLeviLie n a
local notation:max "p" a:arg => lemma47OriginalSplitParabolicLie n a
local notation:max "L" a:arg => lemma47SplitLeviPair a


open private planeDiscrete_realMatrix_skew from ClassicalFPP.SectionFourOrdinaryInducingForm

/-- A real linear Levi acts by skew-adjoint operators for the product
of the usual positive forms on the discrete series of its planes.
A line character contributes no infinitesimal action. -/
theorem LinearDiscreteSeriesPresentation.positive
    {d : Fin n → ℝ} {Z : Representations.{0} (L d)}
    (h : LinearDiscreteSeriesPresentation d Z) : HasRealSplitForm d LieHom.id Z := by
  cases h with
  | @ofTensor O _ _ g _ _ M inst J _ _ F _ _ C k hk χ hχ V hv x same
      e j _ hreal hinc hadj hB f hf iso =>
    have hinj : Function.Injective (Representations.linearMap iso.hom) := by
      apply Function.LeftInverse.injective (g := Representations.linearMap iso.inv)
      intro v
      exact LinearMap.congr_fun (congrArg Representations.linearMap iso.hom_inv_id) v
    refine HasRealSplitForm.of_injection iso.hom hinj
      (HasRealSplitForm.associated same f hf ?_)
    obtain ⟨b, hs, hp, _, _, ha⟩ :=
      hv.exists_positiveForm_of_plane_forms
        (fun i ↦ Nat.lt_of_lt_of_le (by decide : 0 < 2) (hk i))
    refine ⟨b, hs, hp, ?_⟩
    intro Y X hX
    apply ha (j X)
    intro i v u
    obtain ⟨T, hT⟩ := hreal X Y.val hX i
    rw [hT]
    exact planeDiscrete_realMatrix_skew (k i) T v u

variable {d : Fin n → ℝ} {C h : Type} [CommRing C] [HopfAlgebra ℂ C]
  [LieRing h] [LieAlgebra ℂ h] {Q : GKCoordinates C h} [Q.Presentation]
  {ρ : (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) →ₐc[ℂ] C}
  {j : lemma47OriginalSplitLeviLie n d →ₗ⁅ℂ⁆ h} {Z : Representations.{0} Q}

/-- The positive forms on the residual Harish-Chandra module and the
discrete planes give a positive inducing form on each discrete fibre,
including after permutation of the flag. -/
theorem DiscreteSplitFibre.positive (hZ : DiscreteSplitFibre d Q ρ j Z) :
    HasRealSplitForm d j Z := by
  induction hZ with
  | minimal hd χ =>
    let b := innerₛₗ ℂ (E := ℂ)
    have hp (u : ℂ) (hu : u ≠ 0) : 0 < (b u u).re :=
      (re_inner_self_pos (𝕜 := ℂ) («x» := u)).2 hu
    have hs : b.IsSymm := ⟨fun u v ↦ inner_conj_symm v u⟩
    refine ⟨b, hs, hp, ?_⟩
    intro Y X _ v u
    simp only [LieHom.zero_apply, map_zero, LinearMap.zero_apply, add_zero]
  | linear Z h => exact h.positive
  | @symplectic m R j b e g hg hi A hA a k hk hk₂ H irr hu z hz scalar lower =>
    obtain ⟨B₀, hs, hp, ha⟩ :=
      exists_lemma47SplitInducingCoefficient_positiveRealForm e g hg hi a k hk H hu
    refine ⟨B₀, hs, hp, ?_⟩
    intro Y X hX v u
    let d₀ := lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e g
    let Y₀ : lemma47SplitParabolicMatrixLie (S := ℝ) d₀ := ⟨Y.val, Y.property.1⟩
    have he : lemma47OriginalSplitLeviProjection n d₀ (lemma47SplitRealParabolicTangent d₀ Y₀) = X := by
      apply Subtype.ext
      rw [lemma47SplitRealParabolicTangent_projection, hX]
      exact congrArg (fun T : lemma47SplitLeviMatrixLie (S := ℝ) d₀ ↦ (1 : ℂ) ⊗ₜ[ℝ] T.val)
        (lemma47SplitLeviProjection_retraction d₀ Y)
    have h := ha Y₀ v u
    rw [he] at h
    exact h
  | associated same f hf h ih => exact ih.associated same f hf

/-- The Lie algebra projection of a discrete fibre is onto. Its target
is the full fine Levi or the zero algebra of the finite sign group. -/
theorem DiscreteSplitFibre.surjective_unimodular (hZ : DiscreteSplitFibre d Q ρ j Z) :
    Function.Surjective j ∧ ∀ U, LinearMap.trace ℂ h (LieAlgebra.ad ℂ h U) = 0 := by
  cases hZ with
  | minimal hd χ =>
    constructor
    · intro Y
      exact ⟨0, Subsingleton.elim _ _⟩
    · intro Y
      rw [Subsingleton.elim Y 0, map_zero, map_zero]
  | linear Z h => exact ⟨Function.surjective_id, lemma47SplitLevi_trace_ad _⟩
  | symplectic => exact ⟨Function.surjective_id, lemma47SplitLevi_trace_ad _⟩
  | associated => exact ⟨Function.surjective_id, lemma47SplitLevi_trace_ad _⟩

end ClassicalFPP.SectionFour
