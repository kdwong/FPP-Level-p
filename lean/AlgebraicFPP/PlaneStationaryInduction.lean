import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneStationaryInner
import AlgebraicFPP.PlaneKillingParameter
import AlgebraicFPP.PlaneCoarseFlags

/-! Simultaneous normalized induction for all forward reorderings, including singular parameters. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix OrdinaryInduction RationalComodule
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


variable [P.pairCoordinates.Presentation] (K : ABPTV.CompactRealization A)
    (hr : P.AdjointDefinedOverReal) [pr : (splitLevi P (F.H a.val)).Presentation]
    (hs : ∀ i, F.axis i ≠ 0)
    (ho : ∀ i j, i ≠ j → killingForm ℂ (ℂ ⊗[ℝ] g) (F.axis i) (F.axis j) = 0)
    {n : ℂ} (hn : ∀ i, killingForm ℂ (ℂ ⊗[ℝ] g) (F.axis i) (F.axis i) = n)
    {b : Grade r} {m : ℕ} {l : Fin r → ℕ} {x : Fin r → ℝ} {h : ℝ}
    (P₀ : Planes m l x h) (H : BlockOrders x (moving l x h) a b)
    [pQ : (splitLevi P (F.H (face x a))).Presentation]
local notation "I₀" => moving l x h
local notation "par" => SignedOrder.line x (I₀)
local notation "z₀" => face x a

include K hr hs ho hn in
theorem continuous_flags (k : ℂ) (y : Fin r → ℝ) (I : Finset (Fin r)) :
    ∃ D : PlaneFlags P (splitLevi P (F.H a.val)) (Fin r → ℂ) r,
      (∀ d, IsFlag P (u) (F.H d.val) (D.flag d)) ∧
      (∀ d X, (D.split d).projection X = (F.dualAxes a hs ho).coordinates X.val) ∧
      ∀ d t X, (D.character (parameter k y) (parameter k (slope I)) d t).differential X =
        k * n⁻¹ * κ (F.H (SignedOrder.line y I t)) X.val := by
  obtain ⟨D,hF,hD⟩ := F.chambers a hs ho K hr
  refine ⟨D,hF,hD,?_⟩
  intro d t X
  unfold PlaneFlags.character splitLine
  rw [(D.split d).differential,parameter_motion,hD]
  exact F.parameter_apply a hs ho hn k _ _

include K hr hs ho hn P₀ H in
theorem stationary (k : ℂ) :
    ∃ D : PlaneFlags P (splitLevi P (F.H a.val)) (Fin r → ℂ) r,
      (∀ d, IsFlag P (u) (F.H d.val) (D.flag d)) ∧
      (∀ d X, (D.split d).projection X = (F.dualAxes a hs ho).coordinates X.val) ∧
      Nonempty (CommonInner F (rationalStabilizerRestriction P.adjoint (F.H (z₀)))
        (k * n⁻¹) D (parameter k x) (parameter k (slope (I₀)))
        (splitLevi P (F.H (z₀))) a x (I₀)) := by
  obtain ⟨D,hD,he,hi⟩ := F.continuous_flags a K hr hs ho hn k x (I₀)
  obtain ⟨f,hf⟩ := F.restriction a (z₀)
  refine ⟨D,hD,he,F.common_inner D _ _ P₀ H hD (F.levi_coact (z₀)) hf hi
    (fun y ↦ F.outer (z₀) K hr y) ?_⟩
  intro N y S t
  apply F.outer_character (z₀) S _ (par t)
  intro i j hij
  rcases (face_eq x a i j).mp hij with rfl | ⟨h₁,h₂⟩
  · rfl
  exact ((zero_constant P₀ t i).mpr h₁).trans ((zero_constant P₀ t j).mpr h₂).symm

#print axioms continuous_flags
#print axioms stationary
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
