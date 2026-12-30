import ClassicalFPP.RationalSemisimple

/-! In a semisimple representation with a single fixed line, an invariant
linear form is determined by its value on a generator of that line. -/
noncomputable section
open Representation
set_option autoImplicit false
namespace ClassicalFPP

variable {K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]

/-- The assertion holds in arbitrary dimension. -/
theorem invariant_functional_eq (ρ : Representation ℂ K V) [IsSemisimpleRepresentation ρ]
    (u : V) (hline : ∀ x : V, (∀ k, ρ k x = x) → ∃ a : ℂ, x = a • u)
    (f g : V →ₗ[ℂ] ℂ) (hf : ∀ k v, f (ρ k v) = f v) (hg : ∀ k v, g (ρ k v) = g v)
    (he : f u = g u) : f = g := by
  let L := f - g
  have hL (k : K) (x : V) : L (ρ k x) = L x := by simp only [L,LinearMap.sub_apply,hf,hg]
  let S : Subrepresentation ρ :=
    { toSubmodule := LinearMap.ker L
      apply_mem_toSubmodule := by
        intro k x hx
        exact LinearMap.mem_ker.mpr ((hL k x).trans (LinearMap.mem_ker.mp hx)) }
  obtain ⟨T,hT⟩ := exists_isCompl S
  have hi : S.toSubmodule ⊓ T.toSubmodule = ⊥ :=
    congrArg Subrepresentation.toSubmodule hT.inf_eq_bot
  have ht : S.toSubmodule ⊔ T.toSubmodule = ⊤ :=
    congrArg Subrepresentation.toSubmodule hT.sup_eq_top
  apply sub_eq_zero.mp
  apply LinearMap.ext
  intro v
  have hv : v ∈ S.toSubmodule ⊔ T.toSubmodule := by rw [ht]; trivial
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
  have hfix (k : K) : ρ k y = y := by
    have hm : ρ k y - y ∈ S.toSubmodule ⊓ T.toSubmodule :=
      ⟨LinearMap.mem_ker.mpr (by rw [map_sub,hL,sub_self]),
        T.toSubmodule.sub_mem (T.apply_mem_toSubmodule k hy) hy⟩
    rw [hi,Submodule.mem_bot] at hm
    exact sub_eq_zero.mp hm
  obtain ⟨a,rfl⟩ := hline y hfix
  have hu : L u = 0 := sub_eq_zero.mpr he
  change L (x + a • u) = 0
  rw [map_add,LinearMap.mem_ker.mp (show x ∈ LinearMap.ker L from hx),map_smul,hu,smul_zero,add_zero]

end ClassicalFPP
