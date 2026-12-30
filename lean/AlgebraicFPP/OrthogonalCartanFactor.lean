import AlgebraicFPP.OrthogonalCutFixed
import AlgebraicFPP.Symplectic.LieCoordinates

/-! Realization of the first ideal as an algebraic Cartan pair. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
local notation "B" => ℂ ⊗[ℝ] A
local notation "G" => WithConv (A →ₐ[ℝ] ℝ)

open SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {J : Type} [Fintype J] [DecidableEq J] {o : J → J}
  {g : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {F : Type} [CommRing F] [HopfAlgebra ℂ F] {Q : ProperThetaStableParabolic P F}
  {φ : (ℂ ⊗[ℝ] g) ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix o)}
  {s : Set J}
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)
local notation "H" => ((ProperThetaStableParabolic.grading Q) : 𝔤)
local notation "σ" => complexificationConjugation g

open ABPTV
namespace OrthogonalCut
local notation "U₁" => summandTangents Q φ s
local notation "U₂" => summandTangents Q φ sᶜ
local notation "L₁" => block φ s (H)
local notation "L₂" => block φ sᶜ (H)
local notation "A₁" => coordinate (U₁)
local notation "A₂" => coordinate (U₂)

variable (C : OrthogonalCut Q φ s)
  [P.pairCoordinates.Presentation] (K : CompactRealization A)
  (hP : P.AdjointDefinedOverReal)
  (hk : ∀ x : ℂ ⊗[ℝ] A, x*x = x → x = 0 ∨ x = 1)

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]

variable {l : Type} [LieRing l] [LieAlgebra ℝ l] [FiniteDimensional ℝ l] [IsSemisimple ℝ l]
  (θ : l ≃ₗ⁅ℝ⁆ l) (e : (ℂ ⊗[ℝ] l) ≃ₗ⁅ℂ⁆ block φ s Q.grading.val)

local notation "𝔩" => ℂ ⊗[ℝ] l

include C K hP hk in
/-- The first summand, in any specified real form compatible with the
ambient involutions, is an algebraic Cartan pair. -/
theorem cartan_factor (ht : IsCartanInvolution θ)
    (he : ∀ x, (e (complexificationLieEquiv θ x)).val =
      complexificationLieEquiv P.theta (e x).val)
    (hc : ∀ x, (e (complexificationConjugation l x)).val = σ (e x).val) :
    ∃ (D : CartanPair (A₁) l) (_ : D.pairCoordinates.Presentation),
      D.AdjointDefinedOverReal ∧ D.theta = θ ∧
      ∀ Y, (e (D.inclusion Y)).val = P.inclusion (coordinateTangentMap (restrict (U₁)) Y) := by
  obtain ⟨M,R,_,hi,_,_⟩ := C.factor K hP hk
  letI := R
  let N := inLieCoordinates M e
  have hn (Y) : (e (N.inclusion Y)).val = P.inclusion (coordinateTangentMap (restrict (U₁)) Y) := by
    change (e (e.symm (M.inclusion Y))).val = _
    rw [e.apply_symm_apply,hi]
  let D := cartanPair θ N ht (C.compact_image K hP hk θ e N hn he)
  letI : D.pairCoordinates.Presentation := inLieCoordinatesPresentation M e
  let K₁ := compact K (U₁)
  let j := (block φ s (H)).incl.comp e.toLieHom
  have hj : Function.Injective j := Subtype.val_injective.comp e.injective
  have hr (x : B) : restrict (U₁) ((P.pairCoordinatesConjugation hP).coordinate.equiv x) =
      (CoordinateConjugation.complexification (A₁)).equiv (restrict (U₁) x) :=
    (CompactMultiplicity.conjugate_quotient (realRestriction (generated (U₁))) x).symm
  obtain ⟨Γ,hΓ,hσ⟩ := connected_real_subpair (Q := D.pairCoordinates)
    (P.pairCoordinatesConjugation hP) (restrict (U₁)) K₁.algebraicPoints
    (generated_connected (U₁)) j hj hn _ hr (realLieConjugation l) hc
  exact ⟨D,inferInstance,adjoint_real K₁ Γ hΓ hσ,rfl,hn⟩

end OrthogonalCut

end ClassicalFPP.CompactFactor
