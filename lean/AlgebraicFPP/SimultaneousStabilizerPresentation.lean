import AlgebraicFPP.SimultaneousStabilizer
import AlgebraicFPP.ClosedCompactRestriction

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups WithConv
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV
open RationalComodule CompactHecke

variable {A B : Type} [CommRing A] [HopfAlgebra ℝ A]
    [CommRing B] [HopfAlgebra ℂ B]
local notation "C" => ℂ ⊗[ℝ] A

open Langlands.LinearAlgebraicGroups Langlands.HarishChandra
open SectionNine.CompactInduction

variable {l ι : Type} [LieRing l] [LieAlgebra ℂ l] [FiniteDimensional ℂ l]
  [Fintype ι] [DecidableEq ι]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) l} (R : P.Presentation)
  (H : ι → l)
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
local notation "D" => familyStabilizer P.adjoint H
local notation "r" => familyRestriction P.adjoint H
local notation "O" => compactPullback P (r)

variable (Γ : PairConjugation P) (K : CompactRealization A)
  (hΓ : Γ.coordinate = CoordinateConjugation.complexification A)
  (hH : ∀ i, Γ.lie (H i) = H i)

include K hΓ hH in
theorem simultaneous_reductive :
    IsLinearlyReductive.{0} (D) := by
  obtain ⟨Λ,h₁,hΛ,_⟩ := CompactRealization.simultaneous_integral H Γ K hΓ hH
  exact isLinearlyReductive_of_normalizedIntegral
    (CompactRealization.quotient_points (r) (familyRestriction_surjective _ _)) (toConv Λ) hΛ h₁

/-- The pair for the common compact stabilizer and the full ambient
Lie algebra, with its action by complex points. -/
@[instance_reducible] def simultaneousPresentation : (O).Presentation :=
  compactPullbackPresentation P (r) R (familyRestriction_surjective _ _)
    (CompactRealization.quotient_points (r) (familyRestriction_surjective _ _))
    (simultaneous_reductive H Γ K hΓ hH)

theorem simultaneous_fixes (i : ι) :
    (O).adjoint.coact (H i) = H i ⊗ₜ[ℂ] (1 : D) := by
  have hs : AlgebraicPointsSeparate (D) :=
    CompactRealization.quotient_points (r) (familyRestriction_surjective _ _)
  apply tensor_eq_of_separating_functionals (fun p : (D) →ₐ[ℂ] ℂ ↦ p.toLinearMap) hs
  intro p
  rw [LinearMap.tensorComponent_tmul,AlgHom.toLinearMap_apply,map_one,one_smul]
  change atPoint p (O).adjoint (H i) = H i
  rw [show atPoint p (O).adjoint (H i) =
    atPoint (pointPullback (r) (toConv p)).ofConv P.adjoint (H i) from
      compactPullback_point P (r) (toConv p) (H i)]
  exact (familyRestriction_points P.adjoint H _).mp ⟨p,rfl⟩ i

theorem simultaneous_fixes_sum (a : ι → ℂ) :
    (O).adjoint.coact (∑ i, a i • H i) = (∑ i, a i • H i) ⊗ₜ[ℂ] (1 : D) := by
  simp only [map_sum,map_smul,simultaneous_fixes H,TensorProduct.sum_tmul,
    TensorProduct.smul_tmul']

end ClassicalFPP.ABPTV
