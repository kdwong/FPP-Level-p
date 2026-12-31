import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneExchangeBounds
import AlgebraicFPP.PlaneDeformationWalls

/-! The exchange kernel along the moving and sorting parts of the deformation. -/
noncomputable section
open Module
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.PlaneExchange
attribute [local instance 100] LieRing.ofAssociativeRing

variable {W : Type} [AddCommGroup W] [Module ℂ W]
    (d : Mat →ₗ⁅ℂ⁆ End ℂ W) {s t : ℂ} {v : W}

variable {F : Type} [AddCommGroup F] [Module ℂ F] (φ : W →ₗ[ℂ] F) {σ u : ℂ}


variable {r m : ℕ} {l : Fin r → ℕ} {i k j : Fin r}
    {x : Fin r → ℝ} {h y b : ℝ} {d φ}

variable (S : Submodule ℂ W) (hs : ∀ a w, w ∈ S → d a w ∈ S)
    (lowest : ∀ w ∈ S, High d (l i) (l k) w → φ w = 0)
    (strings : ∀ (p q : ℤ) (w : W), Wt d p q w → φ w ≠ 0 →
      (l i:ℤ) ≤ |p| ∧ (l k:ℤ) ≤ |q|)

include hs lowest strings

theorem kernel_threshold (A : Evaluation d φ σ (y : ℂ))
    (D : Planes m l x h) (hd : i ≠ k) (hk : l k ≤ l i)
    (H : Trial l j i k d v) (hv : v ∈ S) (hn : φ v ≠ 0) :
    l i ≤ l j ∧ y = ((l i:ℝ) - l k + 2)/2 := by
  obtain ⟨hu,he,hl⟩ := H.top hd D.ordered hk
  obtain ⟨hne,hparam⟩ := A.obstruction hs (D.degrees k).1 hk lowest strings H.weight hu he hv hn
  exact ⟨hl hne,hparam⟩

theorem active (A : Evaluation d φ σ (y : ℂ))
    (D : Planes m l x h) (J : FirstDegree l x h j)
    (hd : i ≠ k) (hk : l k ≤ l i) (hb : 0 ≤ b)
    (hy : ExchangeParameter l x h b i k y)
    (H : Trial l j i k d v) (hv : v ∈ S) : φ v = 0 := by
  by_contra hn
  obtain ⟨hle,he⟩ := kernel_threshold S hs lowest strings A D hd hk H hv hn
  exact (hy.strict D hb (fun hm ↦ hk.antisymm (hle.trans (J.least k hm)))).ne he.symm

theorem sorting (A : Evaluation d φ σ (y : ℂ))
    (D : Planes m l x h) (J : FirstDegree l x h j)
    (hi : i ∉ moving l x h) (hk : k ∈ moving l x h)
    (hb : 0 ≤ b) (hy : x k + b ≤ x i)
    (H : Trial l j i k d v) (hv : v ∈ S) : φ v = 0 := by
  by_contra hn
  have hg := D.inversion hk hi hb hy
  obtain ⟨hle,_⟩ := kernel_threshold S hs lowest strings A D
    (fun e ↦ hi (e.symm ▸ hk)) hg.le H hv hn
  exact hg.not_ge (hle.trans (J.least k hk))

#print axioms active
#print axioms sorting
end ClassicalFPP.SectionSeven.PlaneExchange
