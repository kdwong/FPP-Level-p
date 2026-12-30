import AlgebraicFPP.AbelianOrdinaryProjection
import AlgebraicFPP.RegularSplitStabilizer
import AlgebraicFPP.SplitInductionGeometry

/-! Split characters of a regular ordinary induction. A functional on
the ambient algebra vanishing on the compact algebra and on the image
of ad H descends to the actual quotient of the Levi. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
namespace ClassicalFPP.OrdinaryGrading
open RationalComodule TauCeti.Comodule ABPTV OrdinaryInduction
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 940000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] (P : CartanPair A g) (H : ℂ ⊗[ℝ] g)
local notation "G" => ℂ ⊗[ℝ] g
local notation "θ" => complexificationLieEquiv P.theta

local notation "B" => rationalStabilizerCoordinate P.adjoint H
local notation "u" => rationalStabilizerRestriction P.adjoint H
local notation "Z" => OrdinaryInduction.SRV.elementCentralizer H

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]


local notation "M" => splitLevi P H

def splitFunctional (ζ : Module.Dual ℂ (ℂ ⊗[ℝ] g)) (hk : ∀ x : P.k, ζ x.val = 0) :
    Module.Dual ℂ (splitQuotient M) := by
  refine (LinearMap.range (M).inclusion.toLinearMap).liftQ
    (ζ.comp (Z).incl.toLinearMap) ?_
  rintro _ ⟨d,rfl⟩
  have hm : P.inclusion (coordinateTangentMap (u) d) ∈ P.k := by
    rw [← show P.inclusion.range = P.k from P.range_eq_fixed]
    exact ⟨_,rfl⟩
  exact hk ⟨_,hm⟩

variable (K : CompactRealization A) [PreconnectedSpace K.K] (hP : P.AdjointDefinedOverReal)
  (hr : complexificationConjugation g H = H)
  (hp : complexificationLieEquiv P.theta H = -H)
  [P.pairCoordinates.Presentation] [(splitLevi P H).Presentation]
  (C : PositiveCartan (ℂ ⊗[ℝ] g)) (hc : C.positiveElement.val = H)
local notation "N" => splitInduction P H K hP hr hp

def regularSplitData (C : PositiveCartan (ℂ ⊗[ℝ] g)) (hc : C.positiveElement.val = H) :
    SplitData N (splitQuotient M) :=
  splitDataOfCartan N (split_projection_onto P H K hP hr hp)
    (regular_split_abelian P H C hc) (regular_split_coaction P H K C hc)

theorem splitFunctional_projection (ζ : Module.Dual ℂ (ℂ ⊗[ℝ] g))
    (hk : ∀ x : P.k, ζ x.val = 0) (hb : ∀ Y, ζ ⁅H,Y⁆ = 0)
    (X : (N).parabolicData.parabolic) :
    ζ X.val = splitFunctional P H ζ hk ((regularSplitData P H K hP hr hp C hc).projection X) := by
  have ht : positiveAdjointSpace H ≤ LinearMap.ker ζ := by
    unfold positiveAdjointSpace
    refine iSup_le fun z ↦ iSup_le fun hz Y hY ↦ ?_
    have he : ⁅H,Y⁆ = z • Y := Module.End.mem_eigenspace_iff.mp hY
    have h := hb Y
    rw [he,map_smul,smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (by intro h0; simpa [h0] using hz)
  have h := LinearMap.mem_ker.mp (ht (projection_difference P H K hP hr hp X))
  rw [map_sub,sub_eq_zero] at h
  exact h

end ClassicalFPP.OrdinaryGrading
