import AlgebraicFPP.CompactTypeSpanImage
import ClassicalFPP.StableComoduleRestriction

/-! Detection of nonzero quotients by a family of compact types. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits TauCeti.Comodule Langlands.HarishChandra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule
namespace Representations

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {I : Type}
  {N Y : Representations.{0} P}

/-- If a compact type is absent from the target, every copy in the
source is contained in the kernel. -/
theorem occurs_in_kernel {W : Representations.{0} P} (q : N ⟶ W)
    (σ : CompactType A) (ho : σ.Occurs N.coaction) (ha : ¬σ.Occurs W.coaction) :
    σ.Occurs (linearKernel q).asGK.coaction := by
  letI := σ.action
  letI := N.coaction
  letI := W.coaction
  letI := (linearKernel q).asGK.coaction
  obtain ⟨a,han⟩ := ho
  let b := (toComoduleHom (morphism_intertwines q)).comp a
  have hb : b.toLinearMap = 0 := by
    by_contra hn
    exact ha ⟨b,hn⟩
  let c := (linearKernel q).codRestrictHom a (fun u ↦ LinearMap.congr_fun hb u)
  refine ⟨c,?_⟩
  intro hc
  apply han
  apply LinearMap.ext
  intro u
  have h : linearMap (kernelInclusion q) (c u) = 0 :=
    (congrArg (linearMap (kernelInclusion q)) (LinearMap.congr_fun hc u)).trans
      (map_zero _)
  exact h

/-- Every nonzero image of a span of multiplicity-one compact types
retains at least one of those types. -/
theorem IsTypeSpan.occurs_of_nonzero {τ : I → CompactType A} {j : N ⟶ Y}
    (hj : IsTypeSpan τ j) (hm : ∀ k, (τ k).OccursOnce Y.coaction)
    (ho : ∀ k, (τ k).Occurs N.coaction)
    {W : Representations.{0} P} (q : N ⟶ W) (hn : q ≠ 0) :
    ∃ k, (τ k).Occurs W.coaction := by
  by_contra! h
  have ha := containsTypes_of_occurs (kernelInclusion q ≫ j)
    (hj.1.comp (kernelInclusion_injective q)) hm
    (fun k ↦ occurs_in_kernel q (τ k) (ho k) (h k))
  apply hn
  apply hom_ext
  apply LinearMap.ext
  intro v
  obtain ⟨w,hw⟩ := hj.2.2 _ _ ha (LinearMap.mem_range_self (linearMap j) v)
  have hv : v ∈ (linearMap (kernelInclusion q)).range := ⟨w,hj.1 hw⟩
  rw [range_kernelInclusion] at hv
  exact hv

end Representations

end ClassicalFPP
