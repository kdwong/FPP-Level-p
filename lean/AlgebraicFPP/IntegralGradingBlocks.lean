import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralSecondGrading

/-! The two pieces of the ordinary grading have respectively scalar
and compact Cartan restrictions to the isotropic planes. -/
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


open PairedAxes

private theorem coord_l (t : Fin R.r) (k : Fin 2) :
    f.axis (discreteCoordinates R t (.inl (decide (k = 0)))) = plusEntry f (index R t k) := by
  fin_cases k <;> rfl
private theorem coord_r (t : Fin R.r) (k : Fin 2) :
    f.axis (discreteCoordinates R t (.inr (decide (k = 0)))) = minusEntry f (index R t k) := by
  fin_cases k <;> rfl

theorem grading_block (i : Fin R.r) :
    planeTracelessProjection (graphBlock f (H₀) i) = 0 := by
  have hc : graphBlock f (H₀) i = (u.val (R.slot (.inr i)):ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext j k
    simp only [graphBlock,Matrix.of_apply,coord_l,coord_r,grading_matrix P hθ f M hf,
      Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,mul_ite,mul_one,mul_zero]
    exact split_plane R _ _ (separate f) (fun b ↦ (u.val b:ℂ)) i j k
  rw [hc]
  apply Subtype.ext
  ext j k
  fin_cases j <;> fin_cases k <;> simp [planeTracelessProjection]

include hr in
theorem central_grading :
    ∃ y : L₀, P.compactAdjoint y.val = y.val ∧
      ∀ i, planeTracelessProjection (graphBlock f y.val i) = planeH := by
  obtain ⟨Y,hy,hm⟩ := paired_grading P hθ f hr
  have hc : Y ∈ (L₀) := by
    change ⁅(H₀),Y⁆ = 0
    apply M.F.faithful
    rw [M.matrix,map_zero,LieHom.map_lie,hm,grading_matrix P hθ f M hf,←lie_skew,
      commutes_full R _ _ (separate f),neg_zero]
  refine ⟨⟨Y,hc⟩,hy,?_⟩
  intro i
  have he : graphBlock f Y i = planeH.val := by
    ext j k
    simp only [graphBlock,Matrix.of_apply,coord_l,coord_r,hm]
    exact rotation_plane R _ _ (separate f) i j k
  change planeTracelessProjection (graphBlock f Y i) = _
  rw [he]
  apply Subtype.ext
  ext j k
  fin_cases j <;> fin_cases k <;> simp [planeTracelessProjection,planeH]

#print axioms central_grading
#print axioms grading_block
end LineAxes
end OrthogonalAxes
end ClassicalFPP.OrdinaryGrading
