import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSuccessiveChamber
import AlgebraicFPP.PlaneExtremalDual
import ClassicalFPP.PositiveGradingBorel
import ClassicalFPP.AdaptedPositiveCartan

/-! Choice of the sign of the imaginary roots on the inducing coefficient. -/

noncomputable section
open Topology LieAlgebra LieModule Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 530000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option Elab.async false

namespace ClassicalFPP

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]

namespace SectionSeven.PlaneRotation
attribute [local instance 100] LieRing.ofAssociativeRing
variable {V ι : Type} [Fintype ι] [AddCommGroup V] [Module ℂ V]

private theorem sign (a : ι → ℂ) (hm : 0 ≤ (∑ i, a i).re)
    (h : ∀ i, a i = 0 ∨ a i = 4 ∨ a i = -4) :
    (∀ i, a i = 0) ∨ ∃ i, a i = 4 := by
  by_cases he : ∃ i, a i = 4
  · exact Or.inr he
  left
  rw [Complex.re_sum] at hm
  have hn (i) : a i = 0 ∨ a i = -4 := (h i).imp_right fun e ↦ e.resolve_left
    (fun h' ↦ he ⟨i,h'⟩)
  have hh (i) (_ : i ∈ Finset.univ) : (a i).re ≤ 0 := by
    rcases hn i with e|e <;> norm_num [e]
  intro i
  refine (hn i).resolve_right fun e ↦ ?_
  exact (Finset.sum_neg' hh ⟨i,Finset.mem_univ _,by norm_num [e]⟩).not_ge hm

omit [h.IsCartanSubalgebra] in
theorem oriented_of_order (C : PositiveCartan g) {p : LieSubalgebra ℂ g}
    (hs : C.h ≤ p) (d : p →ₗ⁅ℂ⁆ End ℂ V) (S : C.h) (k : ι → C.h)
    (he : d (LieSubalgebra.inclusion hs S) = 0)
    (hp : ∀ a : C.h.root, 0 < (a.val C.positiveElement).re →
      (a.val S).re = 0 → 0 ≤ (a.val (∑ i, k i)).re)
    (hw : ∀ i, ∀ X : g, X ≠ 0 → ⁅S.val,X⁆ = 0 → ∀ w : ℂ,
      ⁅(k i).val,X⁆ = w • X → w = 0 ∨ w = 4 ∨ w = -4) :
    Oriented C p d k := by
  intro α hα X hX hn
  have hn₀ : X.val ≠ 0 := fun en ↦ hn ((congrArg d (show X = 0 from Subtype.ext en)).trans
    (map_zero d))
  have hspace : rootSpace C.h (α : C.h → ℂ) ≠ ⊥ := by
    intro hr
    rw [hr] at hX
    exact hn₀ hX
  have hne : (α : C.h → ℂ) ≠ 0 := by
    intro hz
    exact (lt_irrefl (0:ℝ)) (by rwa [show α C.positiveElement = 0 from
      congrFun hz C.positiveElement,Complex.zero_re] at hα)
  let a : C.h.root := ⟨⟨α,hspace⟩,by
    simpa only [LieSubalgebra.root,Finset.mem_filter,Finset.mem_univ,true_and] using
      (show (⟨α,hspace⟩ : LieModule.Weight ℂ C.h g).IsNonZero from hne)⟩
  have hz : α S = 0 := by
    have hb : ⁅LieSubalgebra.inclusion hs S,X⁆ = α S • X :=
      Subtype.ext (IsKilling.lie_eq_smul_of_mem_rootSpace hX S)
    have e := congrArg d hb
    rw [LieHom.map_lie,he,zero_lie,map_smul] at e
    exact (smul_eq_zero.mp e.symm).resolve_right hn
  apply sign (fun i ↦ α (k i))
  · rw [←map_sum]
    exact hp a hα (congrArg Complex.re hz)
  intro i
  exact hw i _ hn₀ ((IsKilling.lie_eq_smul_of_mem_rootSpace hX S).trans (by rw [hz,zero_smul])) _
    (IsKilling.lie_eq_smul_of_mem_rootSpace hX (k i))

#print axioms oriented_of_order
end SectionSeven.PlaneRotation
end ClassicalFPP
