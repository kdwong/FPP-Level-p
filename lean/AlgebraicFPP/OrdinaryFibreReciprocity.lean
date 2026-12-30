import AlgebraicFPP.OrdinaryImageReciprocity

noncomputable section

open Langlands.RealCoveringGroups WithConv LieAlgebra Representation
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

universe u
variable {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates A g} [R : P.Presentation] {L : GKCoordinates B l} [T : L.Presentation]
  (N : NormalizedData P L) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{u} L)
  {V : Type u} [AddCommGroup V] [Module ℂ V]

local notation "D" => N.parabolicData.parabolic

local notation "W" => (pairCharacterTwist χ (N.inflationFunctor.obj Z))
local notation "ε" => N.parameterEvaluation hP χ Z
local notation "r₀" => N.parabolicData.compact.coordinate

open TauCeti.Comodule

/-- Compact reciprocity in terms of the actual group actions. The inducing
compact action is evaluated on every algebraic point. -/
theorem existsUnique_compact_map
    (hspan : (D).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (hinter : ∀ x : (D), x.val ∈ P.inclusion.range →
      x ∈ N.parabolicData.parabolicPair.inclusion.range)
    (c : TauCeti.Comodule ℂ A V) (ψ : V →ₗ[ℂ] (W).V)
    (he : ∀ (p : B →ₐ[ℂ] ℂ) (k : R.K), R.point k = p.comp (r₀).toAlgHom →
      ∀ v, ψ (R.action c k v) = atPoint p (W).coaction (ψ v)) :
    ∃! f : V →ₗ[ℂ] ((N.parameterFunctor χ hP).obj Z).V, (∀ k v, f (R.action c k v) = ((N.parameterFunctor χ hP).obj Z).compactAction k (f v)) ∧
      ∀ v, (ε) (f v) = ψ v := by
  letI := c
  letI := ((N.parameterFunctor χ hP).obj Z).coaction
  letI : TauCeti.Comodule ℂ B V := Corestrict (r₀).toCoalgHom
  letI := (W).coaction
  let t : Hom ℂ B V (W).V := ⟨ψ, by
    apply colinear_of_algebraicPoints T.separates
    intro p v
    obtain ⟨k,hk⟩ := R.point_surjective (p.comp (r₀).toAlgHom)
    have hx := he p k hk v
    rw [R.action_apply,hk] at hx
    refine Eq.trans (congrArg ψ ?_) hx
    change LinearMap.tensorComponent p.toLinearMap
      (TensorProduct.map LinearMap.id (r₀).toCoalgHom.toLinearMap (c.coact v)) = _
    rw [LinearMap.tensorComponent_map]
    rfl⟩
  have hb := N.compactEvaluation_bijective hP χ Z hspan hinter c
  obtain ⟨f₀,hf⟩ := hb.2 t
  let f : Hom ℂ A V ((N.parameterFunctor χ hP).obj Z).V := f₀
  have hv (v : V) : (ε) (f v) = ψ v := DFunLike.congr_fun hf v
  refine ⟨f.toLinearMap,⟨?_,hv⟩,?_⟩
  · intro k v
    rw [← Representations.action_coaction ((N.parameterFunctor χ hP).obj Z),R.action_apply,R.action_apply]
    exact (atPoint_natural (R.point k) f.toLinearMap f.map_coact v).symm
  · rintro j ⟨hk,hj⟩
    let m : Hom ℂ A V ((N.parameterFunctor χ hP).obj Z).V := ⟨j, by
      apply colinear_of_algebraicPoints R.separates
      intro p v
      obtain ⟨k,rfl⟩ := R.point_surjective p
      have hm := hk k v
      rw [← Representations.action_coaction ((N.parameterFunctor χ hP).obj Z),R.action_apply,R.action_apply] at hm
      exact hm⟩
    have eq : m = f := hb.1 (Hom.ext fun v ↦ (hj v).trans (hv v).symm)
    exact congrArg Hom.toLinearMap eq

end ClassicalFPP.OrdinaryInduction.NormalizedData
