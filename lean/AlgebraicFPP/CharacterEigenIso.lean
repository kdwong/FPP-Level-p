import AlgebraicFPP.CompactEigenvector
import AlgebraicFPP.CompactLineUniqueness

/-! Isomorphism criterion in terms of eigenvectors of an algebraic compact character. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

open RationalComodule
variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [R : P.Presentation]
  {T : Type} [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
  (c : TauCeti.Comodule ℂ A T) (b : T ≃ₗ[ℂ] ℂ) (η : GroupLike ℂ A)
  (hb : ∀ k v, b (R.action c k v) = R.point k (η:A) * b v)

include hb in
theorem map_of_character_vector (X : Representations.{0} P) (u : X.V)
    (hu : ∀ k, X.compactAction k u = R.point k (η:A) • u) :
    letI := c
    letI := X.coaction
    ∃ f : TauCeti.Comodule.Hom ℂ A T X.V, f (b.symm 1) = u := by
  letI := c
  letI := X.coaction
  let f := b.toLinearMap.smulRight u
  have h : ∀ k v, f (R.action c k v) = R.action X.coaction k (f v) := by
    intro k v
    rw [X.action_coaction]
    change b (R.action c k v) • u = X.compactAction k (b v • u)
    rw [hb,map_smul,hu,mul_smul,smul_comm]
  refine ⟨⟨f,(R.colinear_iff c X.coaction f).mpr h⟩,?_⟩
  change b (b.symm 1) • u = u
  rw [b.apply_symm_apply,one_smul]

variable [FiniteDimensional ℂ g] (hred : IsLinearlyReductive.{0} A)
  (hc : CentralModuloCharacter P.inclusion (fun D ↦ tangentFunctional A D (η:A)))
  {χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g) →ₐ[ℂ] ℂ}

include hred hc hb in
theorem iso_of_character_vectors (X Y : Representations.{0} P)
    (hX : X.IsIrreducible) (hY : Y.IsIrreducible)
    (hχX : HasInfinitesimalCharacter X.action χ)
    (hχY : HasInfinitesimalCharacter Y.action χ)
    (x : X.V) (y : Y.V) (hx : x ≠ 0) (hy : y ≠ 0)
    (hx' : ∀ k, X.compactAction k x = R.point k (η:A) • x)
    (hy' : ∀ k, Y.compactAction k y = R.point k (η:A) • y) :
    Nonempty (X ≅ Y) := by
  letI := c
  letI := X.coaction
  letI := Y.coaction
  obtain ⟨f,hf⟩ := map_of_character_vector c b η hb X x hx'
  obtain ⟨k,hk⟩ := map_of_character_vector c b η hb Y y hy'
  have hT : Module.finrank ℂ T = 1 := b.finrank_eq.trans (Module.finrank_self ℂ)
  refine iso_of_compact_character hred hc X Y hχX hχY hX hY c hT f k (b.symm 1)
    (by rwa [hf]) (by rwa [hk]) ?_ ?_
  · rw [hf]
    exact compact_eigenvector_differential X x η hx'
  rw [hk]
  exact compact_eigenvector_differential Y y η hy'

end ClassicalFPP.ABPTV
