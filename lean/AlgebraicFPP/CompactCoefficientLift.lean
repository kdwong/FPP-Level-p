import AlgebraicFPP.CompactImagePair
import ClassicalFPP.RationalInducedPair
import ClassicalFPP.OrdinaryParabolicLift

/-! Extension of a compact coefficient to the module induced from the compact algebra. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace Representations
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g h : Type} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates A g} [R : P.Presentation]
  {L : GKCoordinates B g} [S : L.Presentation]
  {H : GKCoordinates B h} [T : H.Presentation]

open OrdinaryInduction

/-- Extend a coefficient from the intersection with the compact algebra.
Only the differential on the intersection is prescribed. -/
theorem extend_compact_coefficient
    (j : h →ₗ⁅ℂ⁆ g) (hj : Function.Injective j)
    (hspan : j.range.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (W : Representations.{0} H) (V : Representations.{0} R.compactImage)
    (φ : V.V →ₗ[ℂ] W.V)
    (hφ : ∀ (x : h) (D : AlgebraicGroupLieAlgebra ℂ A),
      j x = P.inclusion D → ∀ v,
        φ (V.action (R.compactImage.inclusion D) v) = W.action x (φ v)) :
    ∃ (Y : Representations.{0} P) (u : V.V →ₗ[ℂ] Y.V) (b : Y.V →ₗ[ℂ] W.V),
      (∀ x y, b (Y.action (j x) y) = W.action x (b y)) ∧
      (∀ v, b (u v) = φ v) ∧
      ∀ D v, Y.action (P.inclusion D) (u v) = u (V.action (R.compactImage.inclusion D) v) := by
  let k := P.inclusion.range
  let Y := RationalInduction.pairModule k P R.compactImage V R.preservesBracket
    R.image_adjoint R.image_inclusion R.adjoint_differential
  let u := compactLieInducedGenerator k V.action
  let e := LieEquiv.ofInjective j hj
  let d := W.action.comp e.symm.toLieHom
  have hi (X : k.comap j.range.incl) (v : V.V) :
      φ (V.action (parabolicCompactIntersectionInclusion j.range k X) v) =
        d X.val (φ v) := by
    obtain ⟨D,hD⟩ := P.inclusion.surjective_rangeRestrict
      (parabolicCompactIntersectionInclusion j.range k X)
    have he : j (e.symm X.val) = P.inclusion D :=
      (congrArg Subtype.val (e.apply_symm_apply X.val)).trans (congrArg Subtype.val hD).symm
    rw [← hD]
    exact hφ _ D he v
  obtain ⟨F,⟨hgen,hF⟩,_⟩ :=
    existsUnique_parabolicLift_of_sup_eq_top j.range k hspan V.action d φ hi
  refine ⟨Y,u,F,?_,hgen,?_⟩
  · intro x y
    have h := hF (UniversalEnvelopingAlgebra.ι ℂ (e x)) y
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι,
      UniversalEnvelopingAlgebra.lift_ι_apply] at h
    change F (Y.action (j x) y) = W.action (e.symm (e x)) (F y) at h
    rwa [e.symm_apply_apply] at h
  · intro D v
    exact compactLieInducedGenerator_intertwines k V.action (R.compactImage.inclusion D) v

end Representations

end ClassicalFPP
