import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneTensorInclusion
import AlgebraicFPP.PlaneCoefficientInputs

/-! The discrete series of the linear factors and the irreducible compact factor. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 450000

namespace ClassicalFPP.SectionSeven
open SectionSix
open SectionFive (prefixSum)
open Representation Langlands.HarishChandra CategoryTheory OrdinaryInduction RationalComodule
open SectionFour SignedOrder Representations

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [ρ : P.pairCoordinates.Presentation]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] {μ τ : CompactType A}
  (K : ABPTV.CompactRealization A)

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700

namespace MixedFrame
open OrdinaryGrading OrdinaryGrading.SplitMatrices OrdinaryGrading.PairedLines PlaneTensor
open SectionFour.RealPlane OrdinaryGrading.OrthogonalPlanes OrdinaryGrading.PlaneRotation

variable {r b : ℕ} {D : CompactWeightData P}
    {e : Basis (Fin r ⊕ Fin b) ℂ D.h}
    {o : PlaneSigns r b 0 1}
    {J : Type} [Fintype J] [DecidableEq J]
    {R₁ : PairedLines (Fin r × Bool) J} {Θ : Matrix J J ℂ}
    {fit : r ≤ b} (M : MixedFrame fit e o R₁ Θ)
    (x : Fin r → ℝ)
    [pc : (splitLevi P (M.F.H x)).Presentation]

local notation "U₁" => (M.signs.onList (Function.Embedding.refl (Fin r))).pair
local notation "p₀" => pointPullback (F := ℂ) (rationalStabilizerRestriction P.adjoint (M.F.H x))
local notation "inc" => (M.F.L.comp (SRV.elementCentralizer (M.F.H x)).incl).toLinearMap
local notation "mf" => (U₁).frame.gl.toLinearMap
local notation "Zi" => splitLevi P (M.F.H x)

def lifted (w : WithConv ((rationalStabilizerCoordinate P.adjoint (M.F.H x)) →ₐ[ℂ] ℂ))
    (A₀ : Matrix (Fin r × Bool) (Fin r × Bool) ℂ) : Prop :=
  (U₁).SpecialPoint M.columns ((p₀) w) ∧ array M.columns ((p₀) w) = (U₁).along A₀


/-- Restriction to the actual Levi of a product of discrete planes and
a compact factor. The inclusion need not be onto the full tensor. -/
inductive SpinProduct (X : Representations.{0} (Zi)) (k : Fin r → ℕ) : Prop where
  | mk {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
      {P₁ : GKCoordinates B l} [P₁.Presentation] (Z : Representations.{0} P₁)
      {p : Fin r → l →ₗ⁅ℂ⁆ planeLie}
      {c : Fin r → planeOrthogonalCoordinateAlgebra →ₐc[ℂ] B}
      {χ : GroupLike ℂ B} (T : DiscretePlaneTensorRealization Z k p c χ)
      (R : ProductCoordinates p c)
      {W G : Type} [Group G] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (δ : Representation ℂ G W) [IsIrreducible δ] (dim : finrank ℂ W = 2 ^ (b-r))
      (f : X.V →ₗ[ℂ] Z.V ⊗[ℂ] W)
      (U : TensorInclusion X R (inc) (mf) (M.lifted x) δ f) : SpinProduct X k

include K in
theorem on_circles (hc : ∀ t : ℂ ⊗[ℝ] A, t*t=t → t=0 ∨ t=1)
    (T₀ : SpinTorus D e) (X : Representations.{0} (Zi))
    {k : Fin r → ℕ} (hk : ∀ i, 0 < k i)
    (rot : Fin r → AlgebraicGroupLieAlgebra ℂ
      (rationalStabilizerCoordinate P.adjoint (M.F.H x)))
    (ht : ∀ i, ((Zi).inclusion (rot i)).val =
      (2:ℂ) • (D.h.incl (pairedPlane fit (signedAxes e o) i)).val)
    (d : M.SpinProduct x X k) :
    (∀ (Y : SRV.elementCentralizer (M.F.H x)) (v : Fin r → ℝ),
      Y.val = M.F.H v → X.action Y = 0) ∧
    IsCircleSeries (b - r) k rot X.coaction := by
  obtain ⟨Z,T,R,δ,dim,f,U⟩ := d
  let i₀ := Function.Embedding.refl (Fin r)
  constructor
  · intro Y v hv
    apply PlaneTensor.split_zero T X R (inc) (mf) (M.lifted x) δ f U v Y
    change M.F.L Y.val = (U₁).frame.gl (planeDiagonal v)
    rw [hv,M.W.grade]
    exact (M.signs.gl_grade i₀ v (fun i hi ↦ (hi ⟨i,rfl⟩).elim)).symm
  refine .mk δ dim (PlaneTensor.strings T X rot δ f hk
    (PlaneTensor.restricts X R (inc) (mf) (M.lifted x) δ f U rot ?_ ?_))
  · intro i
    change M.F.L ((Zi).inclusion (rot i)).val =
      (U₁).frame.gl ((2:ℂ) • Complex.I • Axes.skewUnit (i,true) (i,false))
    rw [ht,map_smul,M.turns,map_smul,map_smul,M.signs.gl_circle]
    rfl
  intro a ha
  have hl := M.W.signed_lift M.signs M.columns M.tangent i₀ K
    (T₀.reorient (axisFlips o)) M.realColumns fit Complex.I_mul_I M.turns
  exact M.W.lift_reversal M.signs M.columns M.tangent hc hl x a ha

#print axioms on_circles
end MixedFrame
end ClassicalFPP.SectionSeven
