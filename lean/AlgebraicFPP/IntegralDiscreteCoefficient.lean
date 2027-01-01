import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralLeviPoints
import AlgebraicFPP.IntegralInducingTensor

/-! Traceless restriction to the isotropic planes of the ordinary Levi. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven.Axes SectionSeven
attribute [local instance 100] LieRing.ofAssociativeRing

open RationalComodule OrthogonalReflection
open SectionSeven SectionSeven.SignedOrder
namespace OrthogonalAxes

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A : Type} [CommRing A] [HopfAlgebra ℝ A] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  [ρ : P.pairCoordinates.Presentation]
local notation "Idx" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)

local notation "G" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "κ" => killingForm ℂ (G)
variable (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
    {R : IntegralDatum}
    (f : RealFrame (CompactRowIndex (Fin ε) (Fin a)) (CompactRowIndex (Fin δ) (Fin b)) (R.c+R.d) R.c)
local notation "J₀" => signatureRealTensor P hθ f.rectangle
local notation "u₀" => firstAxes R.c R.d

variable (M : LineAxes P hθ f) (hf : 0 < R.f)

open IntegralDatum RowRotation BlockAxes WithConv
local notation "L" => signatureMatrices (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "E" => Fin (R.c+R.d) ⊕ Fin R.c
local notation "Pts" => WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)
variable {P hθ f}
namespace LineAxes

variable (d : Actions P f)
    (hp : HasSignatureAction P)
    (hc : ∀ z : ℂ ⊗[ℝ] A, z*z=z → z=0 ∨ z=1)
    (K : ABPTV.CompactRealization A) (hr : P.AdjointDefinedOverReal)
    (u : Grade R.blockNumber)
local notation "F" => (M.blocks hf).F

open OrdinaryInduction SectionFour
local notation "H₀" => (F).H u.val
local notation "B₀" => rationalStabilizerCoordinate P.adjoint (H₀)
local notation "π₀" => rationalStabilizerRestriction P.adjoint (H₀)
local notation "L₀" => SRV.elementCentralizer (H₀)
local notation "ι" => fun q : B₀ →ₐ[ℂ] ℂ ↦ toConv (q.comp (π₀).toAlgHom)
local notation "ν" => R.parameterAt R.scalarCoordinates R.x
variable [pr : (splitLevi P ((M.blocks hf).F.H u.val)).Presentation]
    (N : NormalizedData P.pairCoordinates (splitLevi P ((M.blocks hf).F.H u.val)))
    (S : SplitData N (Fin R.blockNumber → ℂ))
    (Z : Representations.{0} (splitLevi P ((M.blocks hf).F.H u.val)))


open RealPlane Langlands.LinearAlgebraicGroups
variable {plane : Fin R.r → (SRV.elementCentralizer ((M.blocks hf).F.H u.val)) →ₗ⁅ℂ⁆ planeLie}
  {compact : Fin R.r → planeOrthogonalCoordinateAlgebra →ₐc[ℂ]
      rationalStabilizerCoordinate P.adjoint ((M.blocks hf).F.H u.val)}
  {chi : GroupLike ℂ (rationalStabilizerCoordinate P.adjoint ((M.blocks hf).F.H u.val))}
local notation "c₀" => fun p : B₀ →ₐ[ℂ] ℂ ↦ pointRepresentation d.small ((ι) p)

variable (f) in
/-- The isomorphism of a plane with its graph on the large row sends
a vector $v$ to $(v,v)$. Its image is the positive eigenspace of the
split grading on these four axes. Projection onto the second row gives
the sum of the two lower blocks. -/
def graphBlock (X : G) (i : Fin R.r) : Matrix (Fin 2) (Fin 2) ℂ :=
  let l := fun j : Fin 2 ↦ f.axis (discreteCoordinates R i (.inl (decide (j = 0))))
  let r := fun j : Fin 2 ↦ f.axis (discreteCoordinates R i (.inr (decide (j = 0))))
  Matrix.of fun j k ↦ L X (r j) (l k) + L X (r j) (r k)

omit [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] ρ in
theorem graphBlock_eq {X Y : G} (h : agreesOnPlanes f X Y) (i : Fin R.r) :
    graphBlock f X i = graphBlock f Y i := by
  ext j k
  exact congrArg₂ (· + ·)
    (h i (.inr (decide (j = 0))) (.inl (decide (k = 0))))
    (h i (.inr (decide (j = 0))) (.inr (decide (k = 0))))

theorem coefficient_of_tensor
    (T : DiscretePlaneTensorRealization Z R.l plane compact chi)
    (C : R.CompactBlocks (c₀) compact chi)
    (ht : ∀ i X, plane i X = planeTracelessProjection (graphBlock f X.val i)) :
    M.PlaneCoefficient hf d u Z := by
  constructor
  · intro X Y h
    apply T.action_eq_of_same_planes
    intro i
    rw [ht,ht,graphBlock_eq h]
  intro p q h
  exact same_compact_action T C h

include K hc in
theorem axes_of_tensor (hF : IsFlag P (π₀) (H₀) N)
    (E₀ : CompactWeightData P)
    (hD : E₀.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)
    (t : SpinTorus E₀ (Basis.ofEquivFun
      (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P E₀ hθ hD)))
    (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (T : DiscretePlaneTensorRealization Z R.l plane compact chi)
    (C : R.CompactBlocks (c₀) compact chi) :
    Nonempty (InducingAxes (R := R) N Z (pointRepresentation d.small) hr) := by
  have hc' : R.CompactBlocks
      (fun p : B₀ →ₐ[ℂ] ℂ ↦ pointRepresentation d.small (inducingPoints N (toConv p))) compact chi := by
    change R.CompactBlocks (fun p : B₀ →ₐ[ℂ] ℂ ↦ pointRepresentation d.small
      (toConv (p.comp N.parabolicData.compact.coordinate.toAlgHom))) _ _
    rwa [hF.compact]
  exact tensor_inducing_axes N Z hr (pointRepresentation d.large) (pointRepresentation d.small)
    (balanced_points d K hr E₀ hD t hε hδ) (M.lift_balanced hf d hc u N hF) hf T hc'

#print axioms axes_of_tensor
#print axioms coefficient_of_tensor
end LineAxes
end OrthogonalAxes
end ClassicalFPP.OrdinaryGrading
