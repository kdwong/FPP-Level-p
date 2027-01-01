import SharedGK.Modules.Basic
import AlgebraicFPP.ReflectionCosets

/-! Ordinary restriction to the subgroup of positive determinant.
The inducing action includes the normalizing character. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 320000

namespace ClassicalFPP.ABPTV.ReflectionCosets
variable {K G M V : Type} [Group K] [Group G] [Group M]
    [AddCommGroup V] [Module ℂ V] {i : K →* G}
    (C : ReflectionCosets i) (j : M →* G) (σ : Representation ℂ M V)

/-- In a two-component group a single inducing element in the second
component suffices for the equality $G=P G^+$. -/
theorem parabolic_product (hn : ∃ m, C.det (j m) = -1) (g : G) :
    ∃ m k, g = j m * i k := by
  rcases C.signs g with h|h
  · obtain ⟨k,hk⟩ := C.kernel g h
    exact ⟨1,k,by rw [map_one,one_mul,hk]⟩
  obtain ⟨m,hm⟩ := hn
  obtain ⟨k,hk⟩ := C.kernel ((j m)⁻¹ * g) (by rw [map_mul,map_inv,hm,h]; norm_num)
  exact ⟨m,k,by rw [hk,mul_inv_cancel_left]⟩

/-- The covariance law for a section on the identity component,
written without choosing coordinates on the intersection. -/
def CovariantOn (i : K →* G) (f : K → V) : Prop :=
  ∀ m a b, i a = j m * i b → f a = σ m (f b)

theorem section_determined (hn : ∃ m, C.det (j m) = -1)
    {F H : G → V} (hF : ∀ m g, F (j m * g) = σ m (F g))
    (hH : ∀ m g, H (j m * g) = σ m (H g))
    (e : ∀ k, F (i k) = H (i k)) : F = H := by
  funext g
  obtain ⟨m,k,rfl⟩ := C.parabolic_product j hn g
  rw [hF,hH,e]

/-- Restriction of normalized sections. The extension has the formula
$F(pg)=σ(p)f(g)$. This assertion concerns the covariance condition.
Passage to Harish-Chandra modules is treated separately. -/
theorem section_extension (hn : ∃ m, C.det (j m) = -1) (f : K → V) :
    CovariantOn j σ i f ↔
      ∃! F : G → V, (∀ m g, F (j m * g) = σ m (F g)) ∧ ∀ k, F (i k) = f k := by
  constructor
  · intro hf
    choose a b h using C.parabolic_product j hn
    let F : G → V := fun g ↦ σ (a g) (f (b g))
    have eval (m : M) (k : K) : F (j m * i k) = σ m (f k) := by
      let g := j m * i k
      have he : i (b g) = j ((a g)⁻¹ * m) * i k := by
        rw [map_mul,map_inv,mul_assoc]
        change i (b g) = (j (a g))⁻¹ * g
        exact (eq_inv_mul_iff_mul_eq.mpr (h g).symm)
      change σ (a g) (f (b g)) = _
      rw [hf _ _ _ he,← Module.End.mul_apply,← map_mul,mul_inv_cancel_left]
    have cov (m : M) (g : G) : F (j m * g) = σ m (F g) := by
      obtain ⟨p,k,rfl⟩ := C.parabolic_product j hn g
      rw [← mul_assoc,← map_mul,eval,eval,map_mul,Module.End.mul_apply]
    have res (k : K) : F (i k) = f k := by simpa using eval 1 k
    exact ⟨F,⟨cov,res⟩,fun H hH ↦
      C.section_determined j σ hn hH.1 cov (fun k ↦ (hH.2 k).trans (res k).symm)⟩
  · rintro ⟨F,⟨hF,hf⟩,_⟩ m a b h
    rw [← hf,← hf,h,hF]

/-- Separation of the compact translates after restriction. -/
theorem separates_on_component (hn : ∃ m, C.det (j m) = -1)
    {U : Type} [AddCommGroup U] [Module ℂ U] (π : Representation ℂ G U)
    (e : U →ₗ[ℂ] V) (hc : ∀ m u, e (π (j m) u) = σ m (e u))
    (hs : ∀ u v, (∀ g, e (π g u) = e (π g v)) → u = v)
    (u v : U) (h : ∀ k, e (π (i k) u) = e (π (i k) v)) : u = v := by
  have sect (x : U) (m : M) (g : G) : e (π (j m * g) x) = σ m (e (π g x)) := by
    rw [map_mul,Module.End.mul_apply,hc]
  have he := C.section_determined j σ hn
    (F := fun g ↦ e (π g u)) (H := fun g ↦ e (π g v)) (sect u) (sect v) h
  exact hs u v (congrFun he)

#print axioms section_extension
#print axioms separates_on_component
end ClassicalFPP.ABPTV.ReflectionCosets
