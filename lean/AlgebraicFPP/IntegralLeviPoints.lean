import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralTerminalSymmetry
import AlgebraicFPP.IntegralRowMotions
import AlgebraicFPP.IntegralBalancedReflections
import ClassicalFPP.SectionSixInducingAxes

/-! The compact points preserving the paired tensors belong to the ordinary Levi. -/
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


open Langlands.LinearAlgebraicGroups
local notation "j₀" => RowRotation.insertion P hθ f R.extendedBasis R.initialBasis
local notation "γ" => (CoordinateConjugation.complexification A).pointEquiv

include hc in
theorem lift_balanced (hF : IsFlag P (π₀) (H₀) N) (k : Pts)
    (h : R.PreservesBlocks (pointRepresentation d.large k) (pointRepresentation d.small k)) :
    ∃ p : B₀ →ₐ[ℂ] ℂ, inducingPoints N (toConv p) = k := by
  have hk : pointRepresentation P.adjoint k ((F).H u.val) = (F).H u.val := by
    rw [(F).expand,map_sum]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    rw [map_smul]
    congr 1
    obtain ⟨l,rfl⟩ := R.slot.surjective j
    cases l with
    | inl i =>
      rw [M.blocks_line P hθ f hf,←RowRotation.inserted_basis,d.equivariant hθ hc]
      exact congrArg (j₀) (h.1 i)
    | inr i =>
      rw [M.blocks_plane P hθ f hf,←RowRotation.inserted_basis,←RowRotation.inserted_basis,
        map_add,d.equivariant hθ hc,d.equivariant hθ hc,←map_add,←map_add]
      exact congrArg (j₀) (h.2 i)
  have hs := rationalStabilizerRestriction_surjective P.adjoint (H₀)
  have hh : RingHom.ker (π₀).toAlgHom.toRingHom ≤ RingHom.ker k.ofConv.toRingHom := by
    rw [rationalStabilizerRestriction_kernel, rationalStabilizerIdeal_le_ker_iff_atPoint]
    exact hk
  let q := (π₀).toAlgHom.liftOfSurjective hs k.ofConv hh
  refine ⟨q,?_⟩
  change toConv (q.comp N.parabolicData.compact.coordinate.toAlgHom) = k
  rw [hF.compact]
  exact congrArg toConv (AlgHom.liftOfSurjective_comp _ hs _ hh)

omit [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] in
include K hr in
theorem balanced_points (E₀ : CompactWeightData P)
    (hD : E₀.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)
    (T : SpinTorus E₀ (Basis.ofEquivFun
      (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P E₀ hθ hD)))
    (hε : ε ≤ 1) (hδ : δ ≤ 1) :
    R.BalancedPoints γ (pointRepresentation d.large) (pointRepresentation d.small) := by
  exact ⟨Actions.paired P hθ E₀ hD K hr T hε hδ f d,
    d.first_real hθ K hr,d.second_real hθ K hr⟩

#print axioms lift_balanced
#print axioms balanced_points
end LineAxes
end OrthogonalAxes
end ClassicalFPP.OrdinaryGrading
