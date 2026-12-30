import ClassicalFPP.PairCategory
import ClassicalFPP.ZuckermanComplex

/-! Changes of parabolic equations compatible with intertwining maps. -/

noncomputable section
open scoped Classical

namespace ClassicalFPP.OrdinaryInduction.Angular

set_option autoImplicit false
set_option maxHeartbeats 430000

open CategoryTheory Representations
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [P.Presentation]
  {W : Type} [AddCommGroup W] [Module ℂ W]

/-- A condition on maps from a representation into an inducing space. -/
abbrev Condition (P : GKCoordinates A g) [P.Presentation]
    (W : Type) [AddCommGroup W] [Module ℂ W] :=
  ∀ X : Representations.{0} P, (X.V →ₗ[ℂ] W) → Prop

/-- The same linear change of vectors converts one set of equations
into the other for every test representation. -/
def Changes (a b : Condition P W) : Prop :=
  ∃ T : ∀ X : Representations.{0} P, X.V ≃ₗ[ℂ] X.V,
    (∀ (X Y : Representations.{0} P) (j : X.V →ₗ[ℂ] Y.V), X.Intertwines Y j →
      ∀ v, j (T X v) = T Y (j v)) ∧
    ∀ (X : Representations.{0} P) (e : X.V →ₗ[ℂ] W),
      a X e ↔ b X (e.comp (T X).toLinearMap)

variable {a b c : Condition P W}

theorem Changes.of_iff (h : ∀ X e, a X e ↔ b X e) : Changes a b :=
  ⟨fun X ↦ LinearEquiv.refl ℂ X.V, fun _ _ _ _ _ ↦ rfl, h⟩

theorem Changes.refl (a : Condition P W) : Changes a a :=
  Changes.of_iff (fun _ _ ↦ Iff.rfl)

theorem Changes.trans (h₁ : Changes a b) (h₂ : Changes b c) : Changes a c := by
  obtain ⟨S,hS,hs⟩ := h₁
  obtain ⟨T,hT,ht⟩ := h₂
  refine ⟨fun X ↦ (T X).trans (S X), ?_, ?_⟩
  · intro X Y j hj v
    exact (hS X Y j hj (T X v)).trans (congrArg (S Y) (hT X Y j hj v))
  · intro X e
    exact (hs X e).trans (ht X _)

/-- The defining property of parabolic evaluation. -/
def Represents (a : Condition P W) (X : Representations.{0} P) (e : X.V →ₗ[ℂ] W) : Prop :=
  a X e ∧ ∀ (U : Representations.{0} P) (φ : U.V →ₗ[ℂ] W), a U φ →
    ∃! j : U.V →ₗ[ℂ] X.V, U.Intertwines X j ∧ e.comp j = φ

/-- If the evaluation equations are changed by an invertible
natural map of vectors, the two induced modules are isomorphic. -/
theorem Changes.iso (h : Changes a b)
    {X Y : Representations.{0} P} {e : X.V →ₗ[ℂ] W} {f : Y.V →ₗ[ℂ] W}
    (he : Represents a X e) (hf : Represents b Y f) : Nonempty (X ≅ Y) := by
  obtain ⟨T,hT,ht⟩ := h
  obtain ⟨j,⟨hj,hj'⟩,_⟩ := hf.2 X _ ((ht X e).mp he.1)
  have hb : a Y (f.comp (T Y).symm.toLinearMap) := by
    apply (ht _ _).mpr
    have hh : (f.comp (T Y).symm.toLinearMap).comp (T Y).toLinearMap = f := by
      ext v
      exact congrArg f ((T Y).symm_apply_apply v)
    rw [hh]
    exact hf.1
  obtain ⟨k,⟨hk,hk'⟩,_⟩ := he.2 Y _ hb
  have hkj : k.comp j = LinearMap.id := by
    refine (he.2 X e he.1).unique ⟨intertwines_comp hk hj, ?_⟩
      ⟨intertwines_id X, LinearMap.comp_id _⟩
    rw [← LinearMap.comp_assoc, hk']
    ext v
    have hv : (T Y).symm (j v) = j ((T X).symm v) := by
      apply (T Y).injective
      rw [LinearEquiv.apply_symm_apply, ← hT X Y j hj, LinearEquiv.apply_symm_apply]
    change f ((T Y).symm (j v)) = e v
    rw [hv]
    exact (LinearMap.congr_fun hj' ((T X).symm v)).trans
      (congrArg e ((T X).apply_symm_apply v))
  have hjk : j.comp k = LinearMap.id := by
    refine (hf.2 Y f hf.1).unique ⟨intertwines_comp hj hk, ?_⟩
      ⟨intertwines_id Y, LinearMap.comp_id _⟩
    rw [← LinearMap.comp_assoc, hj']
    ext v
    change e (T X (k v)) = f v
    rw [← hT Y X k hk]
    exact (LinearMap.congr_fun hk' (T Y v)).trans
      (congrArg f ((T Y).symm_apply_apply v))
  exact ⟨isoOfLinearEquiv (LinearEquiv.ofLinearMap j k hjk hkj) hj⟩

end ClassicalFPP.OrdinaryInduction.Angular
