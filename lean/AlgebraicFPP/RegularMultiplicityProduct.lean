import SharedGK.Modules.Basic
import ClassicalFPP.SectionThreeKnappSteinCocycle

noncomputable section
open Filter Topology
set_option autoImplicit false

namespace ClassicalFPP.SectionThree

variable {M N H : Type*} [AddCommGroup M] [Module ℂ M]
    [NormedAddCommGroup N] [NormedSpace ℂ N] [AddCommGroup H] [Module ℂ H]

/-- A factorization of compact multiplicities near a parameter.
The product identity is imposed away from the parameter. For the two
outer maps it suffices to have regular scalar matrix coefficients,
with joint continuity in the input of the last map. -/
def RegularMultiplicityProduct (z : ℂ) (A : M →ₗ[ℂ] H)
    (B : ℂ → M →ₗ[ℂ] N) (C : N →ₗ[ℂ] H) : Prop :=
  ∃ (D : ℂ → M →ₗ[ℂ] H) (E : ℂ → N →ₗ[ℂ] H),
    D z = A ∧ E z = C ∧
    (∀ (x : M) (f : Module.Dual ℂ H), ContinuousAt (fun s ↦ f (D s x)) z) ∧
    (∀ (y : N) (f : Module.Dual ℂ H),
      ContinuousAt (fun p : ℂ × N ↦ f (E p.1 p.2)) (z,y)) ∧
    ∀ᶠ s in 𝓝[≠] z, D s = (E s).comp (B s)

/-- The factorization persists when exponents become equal.
No regularity of an inverse of the internal operator is needed. -/
theorem RegularMultiplicityProduct.specialize {z : ℂ} {A : M →ₗ[ℂ] H}
    {B : ℂ → M →ₗ[ℂ] N} {C : N →ₗ[ℂ] H}
    (h : RegularMultiplicityProduct z A B C)
    (hb : ∀ x, ContinuousAt (fun s ↦ B s x) z) :
    A = C.comp (B z) := by
  obtain ⟨D,E,rfl,rfl,hd,he,hp⟩ := h
  apply LinearMap.ext
  intro x
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro f
  rw [map_sub,sub_eq_zero,LinearMap.comp_apply]
  have hlim : ContinuousAt (fun s ↦ f (E s (B s x))) z :=
    (he (B z x) f).comp (f := fun s ↦ (s, B s x)) (continuousAt_id.prodMk (hb x))
  refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] z)
    ((hd x f).tendsto.mono_left nhdsWithin_le_nhds)
    (hlim.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [hp] with s hs
  exact congrArg f (LinearMap.congr_fun hs x)

/-- For finite multiplicities the ordinary pointwise factorization
also supplies a regular continuation if the internal family is regular. -/
theorem RegularMultiplicityProduct.of_eq [FiniteDimensional ℂ N] {z : ℂ} {A : M →ₗ[ℂ] H}
    {B : ℂ → M →ₗ[ℂ] N} {C : N →ₗ[ℂ] H}
    (h : A = C.comp (B z)) (hb : ∀ x, ContinuousAt (fun s ↦ B s x) z) :
    RegularMultiplicityProduct z A B C := by
  refine ⟨fun s ↦ C.comp (B s),fun _ ↦ C,h.symm,rfl,?_,?_,Eventually.of_forall fun _ ↦ rfl⟩
  · intro x f
    exact (f.comp C).continuous_of_finiteDimensional.continuousAt.comp (hb x)
  · intro y f
    exact (f.comp C).continuous_of_finiteDimensional.continuousAt.comp continuousAt_snd

/-- Incorporating the first change of order into the internal map
gives the identity on the original multiplicity space. -/
theorem RegularMultiplicityProduct.changed_order
    {U : Type*} [AddCommGroup U] [Module ℂ U]
    {z : ℂ} {A : U →ₗ[ℂ] H} (R : U ≃ₗ[ℂ] M)
    (B : ℂ → M →ₗ[ℂ] N) {C : N →ₗ[ℂ] H}
    (h : RegularMultiplicityProduct z (A.comp R.symm.toLinearMap) B C)
    (hb : ∀ x, ContinuousAt (fun s ↦ B s x) z) :
    A = C.comp ((B z).comp R.toLinearMap) := by
  apply LinearMap.ext
  intro x
  have hx := LinearMap.congr_fun (h.specialize hb) (R x)
  simpa only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply] using hx

end ClassicalFPP.SectionThree
