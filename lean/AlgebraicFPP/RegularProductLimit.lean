import SharedGK.Modules.Basic
import AlgebraicFPP.MeromorphicCancellation

noncomputable section

open Filter Topology
set_option autoImplicit false
set_option Elab.async false
namespace ClassicalFPP.SectionThree

variable {M N H : Type*} [AddCommGroup M] [Module ℂ M]
    [NormedAddCommGroup N] [NormedSpace ℂ N] [AddCommGroup H] [Module ℂ H]

/-- The value of the composite is determined by the limit on the
punctured disc. No choice of the value of B at z enters the assertion. -/
theorem RegularMultiplicityProduct.at_limit {z : ℂ} {A : M →ₗ[ℂ] H}
    {B : ℂ → M →ₗ[ℂ] N} {C : N →ₗ[ℂ] H}
    (h : RegularMultiplicityProduct z A B C) {x : M} {y : N}
    (ht : Tendsto (fun s ↦ B s x) (𝓝[≠] z) (𝓝 y)) : A x = C y := by
  obtain ⟨D,E,rfl,rfl,hd,he,hp⟩ := h
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  rw [map_sub, sub_eq_zero]
  have hpair : Tendsto (fun s ↦ (s,B s x)) (𝓝[≠] z) (𝓝 (z,y)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds ht
  refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] z)
    ((hd x l).tendsto.mono_left nhdsWithin_le_nhds) ((he y l).tendsto.comp hpair) ?_
  filter_upwards [hp] with s hs
  exact congrArg l (LinearMap.congr_fun hs x)

/-- An injective complementary factor removes every apparent pole
of the internal operator on this compact multiplicity space. -/
theorem RegularMultiplicityProduct.remove_poles {z : ℂ} {A : M →ₗ[ℂ] H}
    {B : ℂ → M →ₗ[ℂ] N} {C : N →ₗ[ℂ] H}
    (h : RegularMultiplicityProduct z A B C) (hi : Function.Injective C)
    (hm : ∀ x, MeromorphicAt (fun s ↦ B s x) z) :
    ∃ L : M →ₗ[ℂ] N, A = C.comp L ∧
      ∀ x, Tendsto (fun s ↦ B s x) (𝓝[≠] z) (𝓝 (L x)) := by
  have hex (x : M) : ∃ y, Tendsto (fun s ↦ B s x) (𝓝[≠] z) (𝓝 y) := by
    obtain ⟨D,E,rfl,rfl,hd,he,hp⟩ := h
    refine meromorphic_limit_of_injective_image (hm x) E (fun s ↦ D s x) hi (hd x) he ?_
    filter_upwards [hp] with s hs
    exact LinearMap.congr_fun hs x
  choose y hy using hex
  have hxy (x : M) : A x = C (y x) := h.at_limit (hy x)
  let L : M →ₗ[ℂ] N := {
    toFun := y
    map_add' := fun x w ↦ hi (by rw [← hxy, map_add, map_add, hxy x, hxy w])
    map_smul' := fun a x ↦ hi (by simp only [RingHom.id_apply, map_smul, ← hxy]) }
  exact ⟨L,LinearMap.ext hxy,hy⟩

end ClassicalFPP.SectionThree
