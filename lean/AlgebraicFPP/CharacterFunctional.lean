import ClassicalFPP.RationalSemisimple

/-! Eigenfunctionals on a semisimple compact representation. -/
noncomputable section
open Representation
open scoped ComplexConjugate
set_option autoImplicit false
namespace ClassicalFPP

variable {K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
   (ρ : Representation ℂ K V) [IsSemisimpleRepresentation ρ]

/-- Every value of a linear functional transforming by a character is
attained on the corresponding eigenspace. -/
theorem eigenfunctional_value (χ : K → ℂ) (f : V →ₗ[ℂ] ℂ)
    (hf : ∀ k x, f (ρ k x) = χ k * f x) (v : V) :
    ∃ y, (∀ k, ρ k y = χ k • y) ∧ f y = f v := by
  let S : Subrepresentation ρ :=
    { toSubmodule := LinearMap.ker f
      apply_mem_toSubmodule := by
        intro k x hx
        exact LinearMap.mem_ker.mpr (by rw [hf,LinearMap.mem_ker.mp hx,mul_zero]) }
  obtain ⟨T,hT⟩ := exists_isCompl S
  have hi : S.toSubmodule ⊓ T.toSubmodule = ⊥ :=
    congrArg Subrepresentation.toSubmodule hT.inf_eq_bot
  have ht : S.toSubmodule ⊔ T.toSubmodule = ⊤ :=
    congrArg Subrepresentation.toSubmodule hT.sup_eq_top
  have hv : v ∈ S.toSubmodule ⊔ T.toSubmodule := by rw [ht]; trivial
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
  refine ⟨y,?_,by rw [map_add,LinearMap.mem_ker.mp (show x ∈ LinearMap.ker f from hx),zero_add]⟩
  intro k
  have hm : ρ k y - χ k • y ∈ S.toSubmodule ⊓ T.toSubmodule :=
    ⟨LinearMap.mem_ker.mpr (by rw [map_sub,hf,map_smul,smul_eq_mul,sub_self]),
      T.toSubmodule.sub_mem (T.apply_mem_toSubmodule k hy) (T.toSubmodule.smul_mem _ hy)⟩
  rw [hi,Submodule.mem_bot] at hm
  exact sub_eq_zero.mp hm

/-- A nonzero eigenfunctional does not vanish on the generator of the
corresponding character line of multiplicity one. -/
theorem eigenfunctional_generator (χ : K → ℂ) (u : V)
    (hline : ∀ y, (∀ k, ρ k y = χ k • y) → ∃ a : ℂ, y = a • u)
    (f : V →ₗ[ℂ] ℂ) (hf : ∀ k x, f (ρ k x) = χ k * f x)
    (h : ∃ v, f v ≠ 0) : f u ≠ 0 := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨w,hw,he⟩ := eigenfunctional_value ρ χ f hf v
  obtain ⟨a,rfl⟩ := hline w hw
  intro hu
  exact hv (by rw [← he,map_smul,hu,smul_zero])

/-- The restriction of an invariant form to a compact character line
of multiplicity one is nonzero whenever that line is outside the radical. -/
theorem character_norm_ne_zero (χ : K → ℂ) (u : V)
    (hu : ∀ k, ρ k u = χ k • u) (hχ : ∀ k, χ k * conj (χ k) = 1)
    (hline : ∀ y, (∀ k, ρ k y = χ k • y) → ∃ a : ℂ, y = a • u)
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hb : ∀ k x y, b (ρ k x) (ρ k y) = b x y)
    (hn : ∃ v, b u v ≠ 0) : b u u ≠ 0 := by
  refine eigenfunctional_generator ρ χ u hline (b u) ?_ hn
  intro k v
  have h := hb k u v
  rw [hu,map_smulₛₗ,LinearMap.smul_apply,smul_eq_mul] at h
  rw [← h,← mul_assoc]
  change _ = χ k * conj (χ k) * _
  rw [hχ,one_mul]

end ClassicalFPP
