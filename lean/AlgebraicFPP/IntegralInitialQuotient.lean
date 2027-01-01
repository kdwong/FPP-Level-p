import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralTensorDeformation
import AlgebraicFPP.IntegralMatchedLabels
import AlgebraicFPP.IntegralOrderedFrames
import AlgebraicFPP.IntegralLowestTransport
import AlgebraicFPP.SpinSlopeOrder
import AlgebraicFPP.PositiveOrderRefinement
import AlgebraicFPP.PrincipalBasedFlags

/-! The ordinary Langlands datum at a single parameter in the integral orthogonal case. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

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

local notation "G" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)
variable (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
    {R : IntegralDatum}
    (f : RealFrame (CompactRowIndex (Fin ε) (Fin a)) (CompactRowIndex (Fin δ) (Fin b)) (R.c+R.d) R.c)

variable (M : LineAxes P hθ f) (hf : 0 < R.f)

open IntegralDatum RowRotation BlockAxes WithConv
variable {P hθ f}
namespace LineAxes

variable (d : Actions P f)
    (hp : HasSignatureAction P)
    (hc : ∀ z : ℂ ⊗[ℝ] A, z*z=z → z=0 ∨ z=1)
    (K : ABPTV.CompactRealization A) (hr : P.AdjointDefinedOverReal)
    (u : Grade R.blockNumber)

open OrdinaryInduction SectionFour
local notation "H₀" => (M.blocks hf).F.H u.val
local notation "π₀" => rationalStabilizerRestriction P.adjoint (H₀)
local notation "ν" => R.parameterAt R.scalarCoordinates R.x
variable [pr : (splitLevi P ((M.blocks hf).F.H u.val)).Presentation]
    (D : PlaneFlags P (splitLevi P ((M.blocks hf).F.H u.val)) (Fin R.blockNumber → ℂ) R.blockNumber)
    (Z : Representations.{0} (splitLevi P ((M.blocks hf).F.H u.val)))
    (E : CompactWeightData P)
open Langlands.HarishChandra PlaneFlags Module
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
local notation "N" => D.flag u
local notation "S" => D.split u
local notation "B" => M.blocks hf
local notation "rad" => (N).parabolicData.parabolic
variable {m n ε₁ δ₁ : ℕ} {α : SectionSix.Weight m} {β : Weight n}
  {A₀ g₂ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₂] [LieAlgebra ℝ g₂]
  [FiniteDimensional ℝ g₂] [IsSemisimple ℝ g₂] [IsKilling ℂ (ℂ ⊗[ℝ] g₂)]
  {P₀ : CartanPair A₀ g₂} [ρP₀ : P₀.pairCoordinates.Presentation] {D₀ : CompactWeightData P₀} {X : HC.{0} ρP₀.pair}
  {e : Basis (Fin m ⊕ Fin n) ℂ (Dual ℂ D₀.h)} {μ : CompactType A₀}
  {h23 : ABPTV.Theorem23Statement P₀}



local notation "B₀" => rationalStabilizerCoordinate P.adjoint (H₀)
local notation "ι" => fun q : B₀ →ₐ[ℂ] ℂ ↦ toConv (q.comp (π₀).toAlgHom)
open RealPlane Langlands.LinearAlgebraicGroups
variable {plane : Fin R.r → (SRV.elementCentralizer ((M.blocks hf).F.H u.val)) →ₗ⁅ℂ⁆ planeLie}
  {compact : Fin R.r → planeOrthogonalCoordinateAlgebra →ₐc[ℂ]
      rationalStabilizerCoordinate P.adjoint ((M.blocks hf).F.H u.val)}
  {chi : GroupLike ℂ (rationalStabilizerCoordinate P.adjoint ((M.blocks hf).F.H u.val))}
local notation "c₀" => fun p : B₀ →ₐ[ℂ] ℂ ↦ pointRepresentation d.small ((ι) p)



/-- The untwisted tensor product of plane discrete series, the line
character and the trivial representation on the compact remainder.
Both the compact and Lie maps are evaluated in the specified frame. -/
def IsDiscreteDatum : Prop :=
  ∃ (p : Fin R.r → SRV.elementCentralizer (H₀) →ₗ⁅ℂ⁆ planeLie)
    (q : Fin R.r → planeOrthogonalCoordinateAlgebra →ₐc[ℂ] (B₀))
    (χ : GroupLike ℂ (B₀)),
    Nonempty (DiscretePlaneTensorRealization Z R.l p q χ) ∧
    R.CompactBlocks (c₀) q χ ∧
    ∀ i X, p i X = planeTracelessProjection (graphBlock f X.val i)

/-- Only the initial quotient occurs here. No deformation is assumed. -/
def InitialQuotient (P : CartanPair A
      (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
    [P.pairCoordinates.Presentation]
    (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
    (R : IntegralDatum)
    (f : RealFrame (CompactRowIndex (Fin ε) (Fin a)) (CompactRowIndex (Fin δ) (Fin b))
      (R.c+R.d) R.c)
    (J : Representations.{0} P.pairCoordinates) : Prop :=
  ∀ (M : LineAxes P hθ f) (hf : 0 < R.f) (d : Actions P f)
    (a : Grade R.blockNumber), (∀ i, 0 < a.val i) → Function.Injective a.val →
      (∀ i j, R.exponents i < R.exponents j → a.val i < a.val j) →
    let W := M.blocks hf
    let L := splitLevi P (W.F.H a.val)
    ∀ [pr : L.Presentation] (D : PlaneFlags P L (Fin R.blockNumber → ℂ) R.blockNumber),
      IsFlag P (rationalStabilizerRestriction P.adjoint (W.F.H a.val))
        (W.F.H a.val) (D.flag a) →
      (∀ X, (D.split a).projection X = (W.dual a).coordinates X.val) →
      ∃ Z : Representations.{0} L, Z.IsIrreducible ∧ FiniteTypeMultiplicities Z.coaction ∧
        M.IsDiscreteDatum hf d a Z ∧ ProjectsOnto (D.series Z (R.parameterAt R.scalarCoordinates R.x) a) J

#check IsDiscreteDatum
#check InitialQuotient
end LineAxes
end OrthogonalAxes
end ClassicalFPP.OrdinaryGrading
