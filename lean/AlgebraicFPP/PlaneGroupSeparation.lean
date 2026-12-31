import SharedGK.Modules.Basic
import ClassicalFPP.RationalPointSeparation
import ClassicalFPP.PairKernels
import ClassicalFPP.PairTensor

/-! Compact translates separate vectors once the joint kernel is stable under the Lie algebra. -/
noncomputable section
open Module CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 370000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP

namespace Representations
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
    {M : GKCoordinates B l} [R : M.Presentation] (E : Representations.{0} M)


theorem separates_of_lie_kernel {ι W : Type} [AddCommGroup W] [Module ℂ W]
    (p : ι → E.V →ₗ[ℂ] W) (hi : E.IsIrreducible)
    (j : ι) (hn : p j ≠ 0)
    (hd : ∀ x, (∀ i, p i x = 0) → ∀ X : l, ∀ i, p i (E.action X x) = 0)
    (v : E.V) (hv : v ≠ 0) :
    ∃ (k : B →ₐ[ℂ] ℂ) (i : ι), p i (atPoint k E.coaction v) ≠ 0 := by
  let _ := E.coaction
  let S := ⨅ (k : B →ₐ[ℂ] ℂ) (i : ι), LinearMap.ker (p i ∘ₗ atPoint k E.coaction)
  have mem (w : E.V) : w ∈ S ↔ ∀ k i, p i (atPoint k E.coaction w) = 0 := by
    simp only [S,Submodule.mem_iInf,LinearMap.mem_ker,LinearMap.comp_apply]
  have hs (k : B →ₐ[ℂ] ℂ) (x) (hx : x ∈ S) : atPoint k E.coaction x ∈ S := by
    apply (mem _).mpr
    intro t i
    rw [← atPoint_convMul E.coaction (toConv t) (toConv k)]
    exact (mem _).mp hx _ _
  let U := subcomoduleOfAlgebraicPoints R.separates E.coaction S hs
  have hl (X : l) (x) (hx : x ∈ U) : E.action X x ∈ U := by
    apply (mem _).mpr
    intro k i
    rw [E.atPoint_action]
    exact hd _ ((mem _).mp hx k) _ i
  by_contra! h
  have hu : v ∈ U := (mem v).mpr h
  rcases hi.2 U hl with h₀|h₀
  · rw [h₀] at hu; exact hv hu
  apply hn
  ext x
  have hx : x ∈ U := by rw [h₀]; exact TauCeti.Subcomodule.mem_top _
  have he := (mem _).mp hx (1 : WithConv (B →ₐ[ℂ] ℂ)).ofConv j
  rw [atPoint_convOne] at he
  exact he

#print axioms separates_of_lie_kernel
end Representations
end ClassicalFPP
