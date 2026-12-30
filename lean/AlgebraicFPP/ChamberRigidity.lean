import AlgebraicFPP.ChamberConjugacy
import ClassicalFPP.DominantCharacter
import Mathlib.GroupTheory.CosetCover

/-! An automorphism fixing the centre of the enveloping algebra
and preserving a chamber acts pointwise on its Cartan subalgebra. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 2400

namespace ClassicalFPP.PositiveCartan

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  {C : PositiveCartan g}


namespace ChamberConjugacy

/-- The Harish-Chandra isomorphism puts the image of each weight in
its Weyl orbit. Finiteness gives a single Weyl group element for all weights. -/
theorem dual_is_weyl (c : ChamberConjugacy C C) :
    ∃ w : C.rootSystem.weylGroup, ∀ x : Module.Dual ℂ C.h, c.dual x = w • x := by
  letI : Finite C.rootSystem.weylGroup := RootPairing.finite_weylGroup C.rootSystem
  let F (w : C.rootSystem.weylGroup) :=
    c.dual.toLinearMap - (w.val.weightEquiv C.rootSystem C.rootSystem).toLinearMap
  have h : (⋃ w, (LinearMap.ker (F w) : Set (Module.Dual ℂ C.h))) = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨w,hw⟩ := (C.centralCharacter_eq_iff _ _).mp (c.centralCharacter x)
    exact Set.mem_iUnion.mpr ⟨w,LinearMap.mem_ker.mpr (sub_eq_zero.mpr hw)⟩
  obtain ⟨w,hw⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ h
  refine ⟨w,fun x ↦ ?_⟩
  have hx : x ∈ LinearMap.ker (F w) := by rw [hw]; trivial
  have h0 := LinearMap.mem_ker.mp hx
  change c.dual x - w • x = 0 at h0
  exact sub_eq_zero.mp h0

theorem dual_eq_self (c : ChamberConjugacy C C) (x : Module.Dual ℂ C.h) : c.dual x = x := by
  obtain ⟨w,hw⟩ := c.dual_is_weyl
  have he : w = 1 := by
    let _ := C.rootSystem.indexNeg
    by_contra hn
    obtain ⟨i,hi,hinv⟩ := TauCeti.exists_mem_support_mem_inversions_of_ne_one
      C.rootSystem C.rootBase hn
    let j := C.rootSystem.weylGroupToPerm w i
    have hj : ¬ C.rootBase.IsPos j := (TauCeti.mem_inversions C.rootSystem C.rootBase w i).mp hinv |>.2
    apply hj
    apply (C.rootBase_isPos_iff j).mpr
    apply (c.chamber j).mp
    have h := c.dual_apply (C.rootSystem.root i) C.positiveElement
    rw [hw,C.rootSystem.weylGroup_apply_root] at h
    change 0 < (C.rootSystem.root j (c.hEquiv C.positiveElement)).re
    rw [show C.rootSystem.root j (c.hEquiv C.positiveElement) =
      C.rootSystem.root i C.positiveElement from h]
    exact (C.rootBase_isPos_iff i).mp (C.rootBase.isPos_of_mem_support hi)
  rw [hw,he,one_smul]

theorem cartan_eq_self (c : ChamberConjugacy C C) (X : C.h) : c.f X.val = X.val := by
  have he : c.hEquiv X = X := by
    apply C.rootSystem.flip.toPerfPair.injective
    apply LinearMap.ext
    intro ξ₀
    have hx := c.dual_apply ξ₀ X
    rw [c.dual_eq_self] at hx
    exact hx
  exact congrArg Subtype.val he

end ChamberConjugacy
end ClassicalFPP.PositiveCartan
