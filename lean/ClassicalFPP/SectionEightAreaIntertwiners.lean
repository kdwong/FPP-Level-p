import ClassicalFPP.SectionEightAreaCoordinates
import Mathlib.RepresentationTheory.Intertwining

/-! Compact intertwining maps described by the coordinate area forms. -/
noncomputable section
open Matrix Representation
open scoped Classical Matrix
namespace ClassicalFPP.SectionEight.Areas
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false

variable {r δ : ℕ} {K F W : Type*} [Group K] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup W] [Module ℂ W] {τ : Representation ℂ K F} {σ : Representation ℂ K W}

local notation "I" => Index r δ

/-- Linear identification of the multiplicity space, with its values
on all vectors of the twisted exterior square. -/
def equivOfAreas (χ : K → ℂ) (e : F ≃ₗ[ℂ] alternating I) (b : W ≃ₗ[ℂ] ℂ)
    (he : ∀ y k v, areaDual δ y (e (τ k v)) = χ k * areaDual δ y (e v))
    (hb : ∀ k w, b (σ k w) = χ k * b w)
    (hspan : ∀ u : τ.IntertwiningMap σ, ∃ y, ∀ v, b (u v) = areaDual δ y (e v)) :
    (Fin r → ℂ) ≃ₗ[ℂ] τ.IntertwiningMap σ := by
  let a (y : Fin r → ℂ) := b.symm.toLinearMap.comp ((areaDual δ y).comp e.toLinearMap)
  have ha (y : Fin r → ℂ) (v : F) : b (a y v) = areaDual δ y (e v) :=
    b.apply_symm_apply _
  let L : (Fin r → ℂ) →ₗ[ℂ] τ.IntertwiningMap σ :=
    { toFun := fun y ↦ ⟨a y,fun k ↦ LinearMap.ext fun v ↦ by
        change a y (τ k v) = σ k (a y v)
        apply b.injective
        rw [hb,ha,ha,he]⟩
      map_add' := by
        intro y z
        apply IntertwiningMap.ext
        apply LinearMap.ext
        intro v
        change a (y + z) v = a y v + a z v
        apply b.injective
        rw [map_add,ha,ha,ha,map_add,LinearMap.add_apply]
      map_smul' := by
        intro c y
        apply IntertwiningMap.ext
        apply LinearMap.ext
        intro v
        change a (c • y) v = c • a y v
        apply b.injective
        rw [map_smul,ha,ha,map_smul,LinearMap.smul_apply] }
  refine LinearEquiv.ofBijective L ⟨?_,?_⟩
  · intro y z h
    apply areaDual_injective r δ
    apply LinearMap.ext
    intro X
    obtain ⟨v,rfl⟩ := e.surjective X
    rw [← ha,← ha]
    exact congrArg (fun u : τ.IntertwiningMap σ ↦ b (u v)) h
  intro u
  obtain ⟨y,hy⟩ := hspan u
  refine ⟨y,IntertwiningMap.ext (LinearMap.ext fun v ↦ b.injective ?_)⟩
  exact (ha y v).trans (hy v).symm


theorem equivOfAreas_apply (χ : K → ℂ) (e : F ≃ₗ[ℂ] alternating I) (b : W ≃ₗ[ℂ] ℂ)
    (he : ∀ y k v, areaDual δ y (e (τ k v)) = χ k * areaDual δ y (e v))
    (hb : ∀ k w, b (σ k w) = χ k * b w)
    (hspan : ∀ u : τ.IntertwiningMap σ, ∃ y, ∀ v, b (u v) = areaDual δ y (e v))
    (y : Fin r → ℂ) (v : F) :
    b (equivOfAreas χ e b he hb hspan y v) = areaDual δ y (e v) :=
  b.apply_symm_apply _

end ClassicalFPP.SectionEight.Areas
