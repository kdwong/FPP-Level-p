import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralTerminalOdd

/-! The Cartan symmetry of the ordinary integral family in Section 6. -/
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
local notation "Idx" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "L" => signatureMatrices (Fin ε) (Fin a) (Fin δ) (Fin b)

local notation "G" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "κ" => killingForm ℂ (G)
variable (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
    {R : IntegralDatum}
    (f : RealFrame (CompactRowIndex (Fin ε) (Fin a)) (CompactRowIndex (Fin δ) (Fin b)) (R.c+R.d) R.c)
local notation "J₀" => signatureRealTensor P hθ f.rectangle
local notation "u₀" => firstAxes R.c R.d

variable (M : LineAxes P hθ f) (hf : 0 < R.f)

open IntegralDatum RowRotation BlockAxes WithConv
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

/-- The ordinary coefficient before the real exponents are inserted.
Its differential depends only on the discrete planes. Its compact
representation depends only on the small row. -/
structure PlaneCoefficient : Prop where
  lie : ∀ X Y : L₀, agreesOnPlanes f X.val Y.val → Z.action X = Z.action Y
  compact : ∀ p q : B₀ →ₐ[ℂ] ℂ,
    pointRepresentation d.small ((ι) p) = pointRepresentation d.small ((ι) q) →
    atPoint p Z.coaction = atPoint q Z.coaction

include hp hc K hr in
theorem frame_symmetry
    (hF : IsFlag P (π₀) (H₀) N)
    (hD : ∀ X, S.projection X = ((M.blocks hf).dual u).coordinates X.val)
    (hy : ∀ i, 0 < u.val i)
    (ho : ∀ i j, R.exponents i < R.exponents j → u.val i < u.val j)
    (hZ : M.PlaneCoefficient hf d u Z)
    (I : Finset (Fin R.f)) (hI : R.Admissible I) :
    FrameSymmetry N Z S (ν) (R.lineDirection R.scalarCoordinates I) := by
  obtain ⟨k,v,hk,hp',h₀,hv,he⟩ := M.exists_correction hf d hp hc K hr u hy ho ⟨I,hI⟩
  refine (M.blocks hf).frame_of_correction u N S Z k hF hD v h₀ hv (he I hI) ?_ ?_
  · intro x y h
    apply Eq.symm
    apply hZ.lie
    rw [← h]
    exact hp' x.val
  intro p q h
  apply Eq.symm
  apply hZ.compact
  have h' := congrArg (pointRepresentation d.small) h
  rw [map_mul,map_mul,hk,one_mul,mul_one] at h'
  exact h'

#print axioms frame_symmetry
end LineAxes
end OrthogonalAxes
end ClassicalFPP.OrdinaryGrading
