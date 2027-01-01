import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralBorelCartan
import AlgebraicFPP.PlaneCommonLevi

/-! The Borel subalgebra used to evaluate the ordinary coefficient of Lemma 6.3. -/
noncomputable section
open LieModule Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.OrdinaryGrading
open OrdinaryInduction SectionSeven.PlaneRotation RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
open SectionSeven SectionSeven.SignedOrder
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
namespace SplitMatrices
variable (F : SplitMatrices P r J) (a : Grade r)

local notation "G" => ℂ ⊗[ℝ] g
local notation "κ" => killingForm ℂ (G)
local notation "B" => rationalStabilizerCoordinate P.adjoint (F.H a.val)
local notation "u" => rationalStabilizerRestriction P.adjoint (F.H a.val)
local notation "W" => SRV.elementCentralizer (F.H a.val)


open SectionFour.RealPlane Langlands.LinearAlgebraicGroups
variable [P.pairCoordinates.Presentation] [pr : (splitLevi P (F.H a.val)).Presentation]
    (N : NormalizedData P.pairCoordinates (splitLevi P (F.H a.val)))
    (Z : Representations.{0} (splitLevi P (F.H a.val)))
    {I : Type} [Fintype I] [DecidableEq I] {k : I → ℕ}
    {plane : I → (SRV.elementCentralizer (F.H a.val)) →ₗ⁅ℂ⁆ planeLie}
    {compact : I → planeOrthogonalCoordinateAlgebra →ₐc[ℂ]
      rationalStabilizerCoordinate P.adjoint (F.H a.val)}
    {chi : GroupLike ℂ (rationalStabilizerCoordinate P.adjoint (F.H a.val))}
local notation "rad" => N.parabolicData.parabolic

theorem evaluation_of_discrete_tensor (hF : IsFlag P (u) (F.H a.val) N)
    (T : DiscretePlaneTensorRealization Z k plane compact chi)
    (K : W) (hk : P.compactAdjoint K.val = K.val)
    (hH : ∀ i, plane i ⟨F.H a.val,lie_self _⟩ = 0) (hK : ∀ i, plane i K = planeH) :
    ∃ (C : PositiveCartan G) (hh : C.h ≤ rad)
      (hn' : positiveRootSubalgebra C.h C.positiveElement ≤ rad), (∀ i, F.axis i ∈ C.h) ∧
      ∃ (η : Dual ℂ C.h) (φ : Dual ℂ Z.V), φ ≠ 0 ∧
        (∀ x : C.h, ∀ v,
          φ (Z.action (N.parabolicData.projection (LieSubalgebra.inclusion hh x)) v) = η x * φ v) ∧
        (∀ x : positiveRootSubalgebra C.h C.positiveElement, ∀ v,
          φ (Z.action (N.parabolicData.projection (LieSubalgebra.inclusion hn' x)) v) = 0) := by
  obtain ⟨C,s,y,hs,hy,hh,hn',ht,hpos⟩ := F.two_step_cartan a K.val hk K.property _ hF.parabolic
  refine ⟨C,hh,hn',ht,?_⟩
  have he (z : C.h) (v : W) (hv : z.val = v.val) :
      N.parabolicData.projection (LieSubalgebra.inclusion hh z) = v :=
    Subtype.ext ((hF.fixed (LieSubalgebra.inclusion hh z) (show z.val ∈ (W) by rw [hv]; exact v.property)).trans hv)
  refine DiscreteBorel.functional (P := splitLevi P (F.H a.val)) (plane := plane) C hh s y hpos hn' N.parabolicData.projection T ?_ ?_
  · intro i
    exact (congrArg (plane i) (he s ⟨F.H a.val,lie_self _⟩ hs)).trans (hH i)
  intro i
  exact (congrArg (plane i) (he y K hy)).trans (hK i)

#print axioms evaluation_of_discrete_tensor
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
