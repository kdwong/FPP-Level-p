import SharedGK.Modules.Basic
import AlgebraicFPP.RealSectionRestriction
import AlgebraicFPP.ReflectionRegular
import AlgebraicFPP.RealPositiveRestriction

/-! Algebraic extension of finite sections on a subgroup of index two. -/
noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups
open scoped Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 360000

namespace ClassicalFPP.ABPTV
variable {K J M V : Type} [Group K] [Group J] [Group M] [AddCommGroup V] [Module ℂ V]

/-- A regular section with values in a finite dimensional subspace.
The ambient space of the inducing representation may be infinite dimensional. -/
def FiniteSection (H : ComplexAffineGroup K) (F : K → V) : Prop :=
  (∃ U : Submodule ℂ V, Module.Finite ℂ U ∧ ∀ k, F k ∈ U) ∧
  ∀ f : Module.Dual ℂ V, H.Regular (fun k ↦ f (F k))

variable {g l : Type} [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {P : HarishChandraPair K g} {Q : HarishChandraPair J l}

/-- In an algebraic Harish-Chandra module every evaluated orbit is such a section. -/
theorem finite_evaluated_orbit (X : GK.{0} P) (e : X.V →ₗ[ℂ] V) (v : X.V) :
    FiniteSection P.group (fun k ↦ e (X.compactAction k v)) := by
  obtain ⟨U,hu,hd⟩ := X.isGK.1.1 v
  haveI : Module.Finite ℂ U.toSubmodule := hd
  refine ⟨⟨U.toSubmodule.map e, inferInstance, fun k ↦
    ⟨_,U.apply_mem_toSubmodule k hu,rfl⟩⟩, fun f ↦ X.isGK.1.2 v (f.comp e)⟩

namespace ReflectionPair
variable (C : ReflectionPair P Q) (j : M →* J) (σ : Representation ℂ M V)

/-- Extension of a scalar regular function from the subgroup, with no
prescription on the second component. -/
theorem lift_regular {u : K → ℂ} (h : P.group.Regular u) :
    ∃ u' : J → ℂ, Q.group.Regular u' ∧ ∀ k, u' (C.i k) = u k := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨x,rfl⟩ := C.onto b
  exact ⟨fun a ↦ Q.group.point a x, ⟨x,fun _ ↦ rfl⟩,
    fun k ↦ (C.point k x).symm.trans (hb k)⟩

/-- The two regular functions obtained from the two charts are
combined by the idempotents $(1±\det)/2$. -/
theorem regular_section (hn : ∃ m, C.cosets.det (j m) = -1)
    (F : J → V) (hF : ∀ m a, F (j m * a) = σ m (F a))
    (he : FiniteSection P.group (fun k ↦ F (C.i k))) : FiniteSection Q.group F := by
  obtain ⟨m,hm⟩ := hn
  have other (a : J) (ha : C.cosets.det a = -1) :
      ∃ k, a = j m * C.i k := by
    obtain ⟨k,hk⟩ := C.cosets.kernel ((j m)⁻¹ * a) (by rw [map_mul,map_inv,hm,ha]; norm_num)
    exact ⟨k,by rw [hk,mul_inv_cancel_left]⟩
  obtain ⟨⟨U,hU,hu⟩,hf⟩ := he
  constructor
  · refine ⟨U ⊔ U.map (σ m),inferInstance,fun a ↦ ?_⟩
    rcases C.cosets.signs a with ha|ha
    · obtain ⟨k,rfl⟩ := C.cosets.kernel a ha
      exact Submodule.mem_sup_left (hu k)
    obtain ⟨k,rfl⟩ := other a ha
    rw [hF]
    exact Submodule.mem_sup_right ⟨_,hu k,rfl⟩
  intro f
  obtain ⟨r,hr⟩ := C.regular
  obtain ⟨x,hx,h₁⟩ := C.lift_regular (hf f)
  obtain ⟨y,hy,h₂⟩ := C.lift_regular (hf (f.comp (σ m)))
  obtain ⟨z,hz⟩ := ReflectionCosets.regular_left hy ((j m)⁻¹)
  obtain ⟨w,hw⟩ := hx
  refine ⟨(2 : ℂ)⁻¹ • ((1+r)*w+(1-r)*z), fun a ↦ ?_⟩
  simp only [map_smul,map_add,map_mul,map_sub,map_one,hr,hw,hz,smul_eq_mul]
  rcases C.cosets.signs a with ha|ha
  · rw [ha]
    obtain ⟨k,rfl⟩ := C.cosets.kernel a ha
    rw [h₁]
    ring
  rw [ha]
  obtain ⟨k,rfl⟩ := other a ha
  rw [inv_mul_cancel_left,h₂,hF,LinearMap.comp_apply]
  ring

theorem finite_extension (hn : ∃ m, C.cosets.det (j m) = -1)
    (f : K → V) (hf : FiniteSection P.group f)
    (hc : ReflectionCosets.CovariantOn j σ C.i f) :
    ∃ F : J → V, FiniteSection Q.group F ∧ (∀ m a, F (j m * a) = σ m (F a)) ∧
      ∀ k, F (C.i k) = f k := by
  obtain ⟨F,⟨hF,hr⟩,_⟩ := (C.cosets.section_extension j σ hn f).mp hc
  exact ⟨F,C.regular_section j σ hn F hF (by simpa only [hr] using hf),hF,hr⟩

#print axioms finite_extension
end ReflectionPair
end ClassicalFPP.ABPTV
