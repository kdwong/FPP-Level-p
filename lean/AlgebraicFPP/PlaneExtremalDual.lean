import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneExtremal
import AlgebraicFPP.PlaneRotationDual

/-! Restriction to the initial fibre of a product of two-plane
discrete series. Positive noncompact roots raise a rotation by four
in the doubled normalization. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

namespace ClassicalFPP.SectionSeven
open SectionSix


namespace PlaneRotation

attribute [local instance 100] LieRing.ofAssociativeRing

open LieModule

variable {g A : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [IsKilling ℂ g] (H : PositiveCartan g)
    (p : LieSubalgebra ℂ g) (hh : H.h ≤ p)
    (hn : positiveRootSubalgebra H.h H.positiveElement ≤ p)
    [AddCommGroup A] [Module ℂ A]


variable {ι : Type} (d : p →ₗ⁅ℂ⁆ End ℂ A) (k : ι → H.h) (T : ι → End ℂ A)

/-- Only the roots that act nontrivially on the inducing coefficient
are relevant. -/
def Oriented (H : PositiveCartan g) (p : LieSubalgebra ℂ g)
    (d : p →ₗ⁅ℂ⁆ End ℂ A) (k : ι → H.h) : Prop :=
  ∀ (α : Dual ℂ H.h), 0 < (α H.positiveElement).re → ∀ X : p,
    X.val ∈ rootSpace H.h (α : H.h → ℂ) → d X ≠ 0 →
    (∀ i, α (k i) = 0) ∨ ∃ i, α (k i) = 4

include hn in
theorem functional (ht : ∀ i, T i = d (LieSubalgebra.inclusion hh (k i)))
    (ho : Oriented H p d k) (ξ : ι → ℂ)
    (hf : FiniteDimensional ℂ (joint T ξ)) (hw : Nontrivial (joint T ξ))
    (hv : ∀ (f : Dual ℂ A), f ∈ joint T ξ → ∀ (D : End ℂ A) (i : ι),
      ⁅T i,D⁆ = (4 : ℂ) • D → f.comp D = 0) :
    ∃ η : Dual ℂ H.h, ∃ f : Dual ℂ A, f ≠ 0 ∧
        (∀ z v, f (d (LieSubalgebra.inclusion hh z) v) = η z * f v) ∧
        ∀ z v, f (d (LieSubalgebra.inclusion hn z) v) = 0 := by
  let : LieRingModule p A := LieRingModule.compLieHom _ d
  let : LieModule ℂ p A := LieModule.compLieHom _ d
  let D := toEnd ℂ p (Dual ℂ A)
  let j := LieSubalgebra.inclusion hh
  have hd (z : p) (f : Dual ℂ A) : D z f = -(f.comp (d z)) := by
    ext v
    change ⁅z,f⁆ v = _
    rw [Module.Dual.lie_apply]
    rfl
  have hc (z : H.h) (f : Dual ℂ A) (h : f ∈ joint T ξ) : D (j z) f ∈ joint T ξ := by
    rw [hd]
    refine Submodule.neg_mem _ (invariant T h _ fun i ↦ ?_)
    unfold j
    rw [ht,← LieHom.map_lie,← LieHom.map_lie,trivial_lie_zero H.h H.h,map_zero,map_zero]
  have hr (α : Dual ℂ H.h) (hα : 0 < (α H.positiveElement).re) (X : p)
      (hX : X.val ∈ rootSpace H.h (α : H.h → ℂ))
      (f : Dual ℂ A) (h : f ∈ joint T ξ) : D X f ∈ joint T ξ := by
    rw [hd]
    apply Submodule.neg_mem
    by_cases hz : d X = 0
    · rw [hz,LinearMap.comp_zero]
      exact Submodule.zero_mem _
    have hb (i) : ⁅T i,d X⁆ = α (k i) • d X := by
      have hbr : ⁅j (k i),X⁆ = α (k i) • X :=
        Subtype.ext (IsKilling.lie_eq_smul_of_mem_rootSpace hX (k i))
      unfold j at hbr
      rw [ht,← LieHom.map_lie,hbr,map_smul]
    rcases ho α hα X hX hz with h₀|⟨i,hi⟩
    · exact invariant T h _ (fun i ↦ by rw [hb,h₀,zero_smul])
    rw [hv f h _ i (by rw [hb,hi])]
    exact Submodule.zero_mem _
  obtain ⟨η,f,hf₀,he,hz⟩ := highest H p hh hn D (joint T ξ) hc hr
  refine ⟨-η,f,hf₀,?_,?_⟩
  · intro z v
    have e := he z
    rw [hd] at e
    have e' := LinearMap.congr_fun e v
    change -(f (d (j z) v)) = η z * f v at e'
    rw [LinearMap.neg_apply, neg_mul]
    rw [← e',neg_neg]
  intro z v
  have e := hz z
  rw [hd,neg_eq_zero] at e
  exact LinearMap.congr_fun e v

#print axioms functional
end PlaneRotation
end ClassicalFPP.SectionSeven
