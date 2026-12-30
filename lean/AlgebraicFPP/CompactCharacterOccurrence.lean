import AlgebraicFPP.CompactCoefficientLift
import AlgebraicFPP.ConnectedInducingLift
import ClassicalFPP.RationalTwist

/-! Occurrence of a scalar compact character by the induction and restriction adjunctions. -/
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

/-- On a vector space endowed with a scalar rational compact character,
the Lie action of the compact algebra is scalar multiplication by its
differential. -/
theorem scalar_compact_module (P : GKCoordinates A g) [R : P.Presentation]
    (V : Type) [AddCommGroup V] [Module ℂ V] (c : GroupLike ℂ A) :
    ∃ (X : Representations.{0} R.compactImage) (u : X.V ≃ₗ[ℂ] V),
      ∀ D v, u (X.action (R.compactImage.inclusion D) v) =
        tangentFunctional A D (c : A) • u v := by
  letI : TauCeti.Comodule ℂ A V := TauCeti.Comodule.trivial
  let χ := RationalComodule.twist (V := V) c
  have hd (D : AlgebraicGroupLieAlgebra ℂ A) (v : V) :
      LinearMap.tensorComponent (tangentFunctional A D) (χ.coact v) =
        tangentFunctional A D (c : A) • v := by
    have hχ : χ.coact v = v ⊗ₜ[ℂ] (c : A) := by
      change RationalComodule.shift V (c : A) (v ⊗ₜ[ℂ] (1 : A)) = _
      rw [RationalComodule.shift,LinearMap.lTensor_tmul]
      simp
    rw [hχ,LinearMap.tensorComponent_tmul]
  let X := R.compactImageModule χ
  refine ⟨X,LinearEquiv.refl ℂ V,?_⟩
  intro D v
  have he := LinearMap.congr_fun (X.differential D) v
  change X.action (R.compactImage.inclusion D) v =
    LinearMap.tensorComponent (tangentFunctional A D) (X.coaction.coact v) at he
  change X.action (R.compactImage.inclusion D) v = tangentFunctional A D (c : A) • v
  have hχ : X.coaction = χ := R.compactImageModule_coaction χ
  rw [he,hχ]
  exact hd D v

/-- Occurrence of a character in an ordinary series from equality
of differentials on the compact part of the inducing algebra. -/
theorem compact_character_occurs
    (r : GKCoordinates.CompactRestriction P L)
    (hc : ∀ x : B, x*x = x → x = 0 ∨ x = 1)
    (j : h →ₗ⁅ℂ⁆ g) (hj : Function.Injective j) (ji : j.comp H.inclusion = L.inclusion)
    (hspan : j.range.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    {W : Representations.{0} H} {M : Representations.{0} L} {Z : Representations.{0} P}
    {e : Z.V →ₗ[ℂ] M.V} (hM : IsCoinduced j W M)
    (he : IsZuckerman r.coordinate.toCoalgHom.toLinearMap M Z e)
    (c : GroupLike ℂ A) (w : W.V) (hw : w ≠ 0)
    (hχ : ∀ (x : h) (D : AlgebraicGroupLieAlgebra ℂ A), j x = P.inclusion D →
      ∀ v, W.action x v = tangentFunctional A D (c : A) • v) :
    ∃ z : Z.V, z ≠ 0 ∧
      ∀ D, Z.action (P.inclusion D) z = tangentFunctional A D (c : A) • z := by
  obtain ⟨V,φ,hφ⟩ := scalar_compact_module P W.V c
  obtain ⟨Y,u,b,hb,hu,hy⟩ :=
    extend_compact_coefficient j hj hspan W V φ.toLinearMap (by
      intro x D h v
      exact (hφ D v).trans (hχ x D h (φ v)).symm)
  have hn : b (u (φ.symm w)) ≠ 0 := by rw [hu]; simpa using hw
  obtain ⟨F,hF,h₀⟩ := lift_inducing_map r hc j ji hM he Y b hb _ hn
  refine ⟨_,h₀,fun D ↦ ?_⟩
  have hv : V.action (R.compactImage.inclusion D) (φ.symm w) =
      tangentFunctional A D (c : A) • φ.symm w :=
    φ.injective ((hφ D _).trans (map_smul φ _ _).symm)
  rw [← hF.1 (P.inclusion D)]
  change F (Y.action (P.inclusion D) (u (φ.symm w))) = _
  rw [hy,hv,map_smul,map_smul]

end Representations

end ClassicalFPP
