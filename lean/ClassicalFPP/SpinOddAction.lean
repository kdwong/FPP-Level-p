import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorCliffordGrading
import Mathlib.LinearAlgebra.CliffordAlgebra.Even
import ClassicalFPP.SpinCovariance

noncomputable section

open CliffordAlgebra Langlands.RealCoveringGroups

namespace ClassicalFPP.SpinClifford

variable {I : Type} [Fintype I]

variable [LinearOrder I]

local notation "Q" => form I
local notation "b" => Pi.basisFun ℂ I
local notation "Ω" => normalizedCoordinateCliffordVolume Q b

/-- In odd dimension the product of a vector and the volume element is even. -/
private def oddGenerator (ho : Odd (Fintype.card I)) :
    (I → ℂ) →ₗ[ℂ] CliffordAlgebra.even Q :=
  ((LinearMap.mulRight ℂ Ω).comp (CliffordAlgebra.ι Q)).codRestrict
    (CliffordAlgebra.even Q).toSubmodule fun v ↦ by
      apply (cliffordInvolute_eq_self_iff_mem_even Q _).mp
      change CliffordAlgebra.involute (CliffordAlgebra.ι Q v * Ω) = _
      rw [map_mul, involute_ι, normalizedCoordinateCliffordVolume, map_smul,
        complexCliffordOrderedBasis_involute Q b form_ortho, Finset.card_univ,
        ho.neg_one_pow, neg_one_smul, smul_neg, neg_mul_neg]
      rfl

/-- The volume element has square one and commutes with each even product. -/
private theorem oddGenerator_mul (ho : Odd (Fintype.card I)) (x y : I → ℂ) :
    (oddGenerator ho x).val * (oddGenerator ho y).val =
      CliffordAlgebra.ι Q x * CliffordAlgebra.ι Q y := by
  have he := normalizedCoordinateCliffordVolume_commute_even Q b form_ortho
    (oddGenerator ho y).val (oddGenerator ho y).property
  change CliffordAlgebra.ι Q x * Ω * (oddGenerator ho y).val = _
  rw [mul_assoc, he.eq]
  change CliffordAlgebra.ι Q x * (CliffordAlgebra.ι Q y * Ω * Ω) = _
  rw [mul_assoc (CliffordAlgebra.ι Q y), normalizedCoordinateCliffordVolume_sq
    Q b form_ortho form_coordinate, mul_one]

private def oddRetraction (ho : Odd (Fintype.card I)) :
    CliffordAlgebra Q →ₐ[ℂ] CliffordAlgebra.even Q :=
  CliffordAlgebra.lift Q ⟨oddGenerator ho, fun v ↦
    Subtype.ext ((oddGenerator_mul ho v v).trans (CliffordAlgebra.ι_sq_scalar Q v))⟩

/-- Extend the given even Clifford action by multiplication by the normalized volume. -/
def oddCliffordAction (ho : Odd (Fintype.card I)) :
    CliffordAlgebra Q →ₐ[ℂ] Module.End ℂ (standardSpace I) :=
  (oddCliffordEquiv ho).toAlgHom.comp (oddRetraction ho)

/-- The restriction is the prescribed even Clifford action. -/
theorem oddCliffordAction_even (ho : Odd (Fintype.card I)) (z : CliffordAlgebra.even Q) :
    oddCliffordAction ho z.val = oddCliffordEquiv ho z := by
  have he : (oddRetraction ho).comp (CliffordAlgebra.even Q).val =
      AlgHom.id ℂ (CliffordAlgebra.even Q) := by
    apply CliffordAlgebra.even.algHom_ext
    apply CliffordAlgebra.EvenHom.ext
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change oddRetraction ho (CliffordAlgebra.ι Q x * CliffordAlgebra.ι Q y) = _
    rw [map_mul, oddRetraction, CliffordAlgebra.lift_ι_apply, CliffordAlgebra.lift_ι_apply]
    exact Subtype.ext (oddGenerator_mul ho x y)
  exact congrArg (oddCliffordEquiv ho) (DFunLike.congr_fun he z)

/-- The full Clifford action induces the existing actual odd spin representation. -/
theorem oddCliffordAction_representation (ho : Odd (Fintype.card I)) :
    fullRepresentation (oddCliffordAction ho) = oddRepresentation ho := by
  apply DFunLike.ext
  intro g
  apply LinearMap.ext
  intro v
  exact congrArg (fun T : Module.End ℂ (standardSpace I) ↦ T v)
    (oddCliffordAction_even ho (realSpinToComplexEvenClifford (fun _ : I ↦ (-1 : ℝ)) g))

/-- Odd-dimensional Clifford multiplication is equivariant for that actual spin action. -/
theorem odd_multiplication_covariant (ho : Odd (Fintype.card I))
    (g : compactSpin I) (v : I → ℂ) (x : standardSpace I) :
    multiplication (oddCliffordAction ho) (vectorRepresentation g v) (oddRepresentation ho g x) =
      oddRepresentation ho g (multiplication (oddCliffordAction ho) v x) := by
  simpa only [oddCliffordAction_representation] using
    multiplication_covariant (oddCliffordAction ho) g v x

end ClassicalFPP.SpinClifford
