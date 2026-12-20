import ClassicalFPP.CompactRealPoints
import ClassicalFPP.SectionFourCentralOrdinaryCompactPair

/-! The inclusion of the original compact inducing subgroup
and the restriction identity for its real evaluations. -/

noncomputable section

open AlgebraicGeometry Scheme WithConv
open Langlands.AlgebraicGeometry ClassicalFPP.RationalComodule
open scoped TensorProduct CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour

variable {n s : ℕ} (hs : 2 * s ≤ n)

local notation "Areal" => compactSymplecticCoordinateAlgebra n
local notation "Oreal" => centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "K" => points ℝ (Spec (CommRingCat.of Areal)) ℝ
local notation "C" => WithConv (Oreal →ₐ[ℝ] ℝ)
local notation "χ" => Spec.mapMulEquiv (R := ℝ) (S := Areal) (T := ℝ)

/-- On real points the compact inducing subgroup is included by restriction
along the quotient of the original compact coordinate algebra. -/
def centralOrdinaryCompactRealInclusion : C →* K :=
  (χ).toMonoidHom.comp (BialgHom.mapDomain (centralOriginalOrdinaryCompactRestriction s hs).hom)

theorem centralOrdinaryCompactRealInclusion_injective :
    Function.Injective (centralOrdinaryCompactRealInclusion hs) := by
  intro p q h
  have h' := (χ).injective h
  apply WithConv.ext
  apply AlgHom.ext
  intro a
  obtain ⟨b, rfl⟩ := centralOriginalOrdinaryCompactRestriction_surjective s hs a
  exact AlgHom.congr_fun (congrArg WithConv.ofConv h') b

private theorem realPoint_restriction_evaluation
    {A B : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
    (f : A →ₐc[ℝ] B) (p : WithConv (B →ₐ[ℝ] ℝ)) :
    (CompactRealPoints.pointHom A
      (Spec.mapMulEquiv (R := ℝ) (S := A) (T := ℝ) (BialgHom.mapDomain f p))).ofConv =
      (complexPointHom B p).ofConv.comp
        (Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ) f).toAlgHom := by
  rw [CompactRealPoints.pointHom_apply, MulEquiv.symm_apply_apply, complexPointHom_apply]
  apply Algebra.TensorProduct.ext_ring
  apply AlgHom.ext
  intro a
  rfl

/-- Complexification of real evaluation commutes with the original compact
restriction map of the ordinary inducing subgroup. -/
theorem centralOrdinaryCompactRealInclusion_evaluation
    (p : C) :
    (CompactRealPoints.pointHom Areal (centralOrdinaryCompactRealInclusion hs p)).ofConv =
      (complexPointHom Oreal p).ofConv.comp (centralOriginalOrdinaryComplexRestriction s hs).toAlgHom :=
  realPoint_restriction_evaluation (centralOriginalOrdinaryCompactRestriction s hs).hom p

end ClassicalFPP.SectionFour
