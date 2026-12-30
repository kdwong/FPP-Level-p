import AlgebraicFPP.ConnectedCompactCharacter
import AlgebraicFPP.CharacterSubquotient
import AlgebraicFPP.CompactEigenvector

/-! Selection of a simple constituent by a scalar compact character. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace Representations
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [R : P.Presentation] {Z : Representations.{0} P}

/-- Separation by a scalar coefficient forces every compact character
space to have dimension at most one. -/
theorem line_of_scalar_evaluation (f : Z.V →ₗ[ℂ] ℂ)
    (hs : ∀ v, (∀ k, f (Z.compactAction k v) = 0) → v = 0)
    (χ : R.K → ℂ) (v : Z.V) (hv : v ≠ 0) (he : ∀ k, Z.compactAction k v = χ k • v)
    (w : Z.V) (hw : ∀ k, Z.compactAction k w = χ k • w) :
    ∃ a : ℂ, w = a • v := by
  have hn : f v ≠ 0 := by
    intro h
    apply hv (hs v ?_)
    intro k
    rw [he,map_smul,h,smul_zero]
  refine ⟨f w / f v,sub_eq_zero.mp (hs _ ?_)⟩
  intro k
  rw [map_sub,map_smul,hw,he,map_sub,map_smul,map_smul,map_smul,
    smul_comm (f w / f v) (χ k),smul_eq_mul (f w / f v),div_mul_cancel₀ _ hn,sub_self]

/-- In a connected compact group, a tangent character occurring in an
admissible representation with a separating scalar evaluation determines
a simple subquotient retaining the character. -/
theorem simple_of_scalar_evaluation
    (hc : ∀ z : A, z*z = z → z = 0 ∨ z = 1)
    (ha : FiniteTypeMultiplicities Z.coaction) (f : Z.V →ₗ[ℂ] ℂ)
    (hs : ∀ v, (∀ k, f (Z.compactAction k v) = 0) → v = 0)
    (η : GroupLike ℂ A) (v : Z.V) (hv : v ≠ 0)
    (he : ∀ D, Z.action (P.inclusion D) v = tangentFunctional A D (η:A) • v) :
    (∀ w, (∀ D, Z.action (P.inclusion D) w = tangentFunctional A D (η:A) • w) →
      ∃ a : ℂ, w = a • v) ∧
    ∃ J : HC.{0} R.pair, Simple J ∧ J.obj.IsSubquotient Z ∧
      ∃ u : J.obj.V, u ≠ 0 ∧
        ∀ D, J.obj.lieAction (P.inclusion D) u = tangentFunctional A D (η:A) • u := by
  let χ := fun k ↦ R.point k (η:A)
  have h := eigenvector_of_compact_differential (Z := Z) hc η v he
  have hl := line_of_scalar_evaluation (Z := Z) f hs χ v hv h
  refine ⟨fun w hw ↦ hl w (eigenvector_of_compact_differential (Z := Z) hc η w hw),?_⟩
  have ha' := (R.multiplicities_iff Z.coaction).mpr ha
  rw [Z.action_coaction] at ha'
  obtain ⟨J,q,hJ,_,hn,hq,_,hj⟩ := ABPTV.character_simple_subquotient Z χ v h ha' hv hl
  exact ⟨J,hJ,hj,_,hn,ABPTV.compact_eigenvector_differential (P := P) J.obj _ η hq⟩

end Representations

end ClassicalFPP
