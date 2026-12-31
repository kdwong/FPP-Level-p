import SharedGK.Modules.Basic
import AlgebraicFPP.PlanePositiveMaps

/-! Frobenius reciprocity under the single product determinant constraint. -/
noncomputable section
open Module Representation Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false

namespace ClassicalFPP.SectionSeven.ParityTensor
variable {V Y W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup W] [Module ℂ W] {s : End ℂ V} {t : End ℂ Y}


variable {K H : Type} [Group K] [Group H] {χ : K →* ℤˣ} {ψ : H →* ℤˣ}
    {ρ : Representation ℂ K V} {σ : Representation ℂ H Y}
    {F : Type} [AddCommGroup F] [Module ℂ F] {α : Representation ℂ K F}
    {r : K} (R : Reflection χ r)


variable {e : Y →ₗ[ℂ] V} {j : K →* H} {γ : Representation ℂ H F}

def FullFrobenius (j : K →* H) (ρ : Representation ℂ K V) (σ : Representation ℂ H Y)
    (e : Y →ₗ[ℂ] V) (γ : Representation ℂ H F) :=
  ∀ f : F →ₗ[ℂ] V, (∀ k v, f (γ (j k) v) = ρ k (f v)) →
    ∃ b : F →ₗ[ℂ] Y, (∀ h v, b (γ h v) = σ h (b v)) ∧ ∀ v, e (b v) = f v

include R in
theorem positive_extension
    (T : Orientation χ ρ) (U : Orientation ψ σ) (hu : Preserves U.op T.op e)
    (hf : FullFrobenius j ρ σ e γ)
    (f : F →ₗ[ℂ] V) (h : ∀ k, χ k = 1 → ∀ v, f (γ (j k) v) = ρ k (f v)) :
    ∃ b : F →ₗ[ℂ] Y, (∀ t, ψ t = 1 → ∀ v, b (γ t v) = σ t (b v)) ∧
      ∀ v, e (b v) = f v := by
  obtain ⟨a,b,ha,hb,he⟩ := split_positive R (α := γ.comp j) T f h
  obtain ⟨g,hg,eg⟩ := hf a ha
  obtain ⟨q,hq,eq⟩ := hf b hb
  refine ⟨(2 : ℂ)⁻¹ • (g + U.op.comp q),?_,?_⟩
  · intro t ht v
    simp only [LinearMap.smul_apply,LinearMap.add_apply,LinearMap.comp_apply,hg,hq,
      U.twist,ht,signValue_one,one_smul,map_smul,map_add]
  intro v
  simp only [LinearMap.smul_apply,LinearMap.add_apply,LinearMap.comp_apply,map_smul,map_add,
    eg,← hu (q v),eq]
  exact (he v).symm

include R in
theorem separates_positive (hj : ∀ k, ψ (j k) = χ k)
    (he : ∀ k y, e (σ (j k) y) = ρ k (e y))
    (hd : ∀ y, (∀ t, e (σ t y) = 0) → y = 0) (y : Y)
    (hy : ∀ t, ψ t = 1 → e (σ t y) = 0) : y = 0 := by
  apply hd y
  intro t
  rcases Int.units_eq_one_or (ψ t) with ht|ht
  · exact hy t ht
  have h := hy (j r * t) (by rw [map_mul,hj,R.sign,ht,Int.units_mul_self])
  rw [map_mul,End.mul_apply,he] at h
  have h₀ := congrArg (ρ r) h
  rwa [R.twice,map_zero] at h₀

#print axioms positive_extension
#print axioms separates_positive
end ClassicalFPP.SectionSeven.ParityTensor
