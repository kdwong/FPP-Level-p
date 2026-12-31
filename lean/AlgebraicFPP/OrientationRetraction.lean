import AlgebraicFPP.OrientationRestriction
import ClassicalFPP.AlgebraicKnappStein

/-! A retraction preserving both orientations. -/
noncomputable section
open CategoryTheory Representation Module Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP.SectionSeven
open RationalComodule Representations
variable {A g K : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  [Group K] {P : GKCoordinates A g} [P.Presentation]
  (κ : K →* WithConv (A →ₐ[ℂ] ℂ)) (hk : SeparatingPointFamily fun k ↦ (κ k).ofConv)
  {X Y : Representations.{0} P} {χ : K →* ℤˣ}

include hk in
/-- Averaging a retraction with its conjugate by the two involutions
gives a retraction of joint modules preserving orientation. -/
theorem orientation_retraction (i : Y ⟶ X) (q : X ⟶ Y) (h : i ≫ q = 𝟙 Y)
    (T : Orientation χ ((pointRepresentation X.coaction).comp κ))
    (S : Orientation χ ((pointRepresentation Y.coaction).comp κ))
    (hT : ∀ z v, T.op (X.action z v) = X.action z (T.op v))
    (hS : ∀ z v, S.op (Y.action z v) = Y.action z (S.op v))
    (hi : ∀ y, linearMap i (S.op y) = T.op (linearMap i y)) :
    ∃ p : X ⟶ Y, i ≫ p = 𝟙 Y ∧ ∀ v, linearMap p (T.op v) = S.op (linearMap p v) := by
  let f := (2:ℂ)⁻¹ • (restrictMorphism κ q + S.conjugate T (restrictMorphism κ q))
  have hf (v) : f v = (2:ℂ)⁻¹ • (linearMap q v + S.op (linearMap q (T.op v))) := rfl
  have he (z v) : f (X.action z v) = Y.action z (f v) := by
    have eq (w) : linearMap q (X.action z w) = Y.action z (linearMap q w) :=
      (morphism_intertwines q).1 z w
    rw [hf,hT,eq,eq,hS,hf,map_smul,map_add]
  refine ⟨ofCompactIntertwiner κ hk f he,?_,?_⟩
  · apply Representations.hom_ext
    apply LinearMap.ext
    intro y
    have hq (w) : linearMap q (linearMap i w) = w := LinearMap.congr_fun (congrArg linearMap h) w
    change f (linearMap i y) = y
    rw [hf,← hi,hq,hq,← End.mul_apply,S.square,End.one_apply,← two_smul ℂ,
      inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
  · intro v
    change f (T.op v) = S.op (f v)
    rw [hf,hf,map_smul,map_add,← End.mul_apply,T.square,End.one_apply,
      ← End.mul_apply,S.square,End.one_apply,add_comm]

end ClassicalFPP.SectionSeven
