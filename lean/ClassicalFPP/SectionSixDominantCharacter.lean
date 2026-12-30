import ClassicalFPP.RealInfinitesimalCharacter
import ClassicalFPP.HarishChandraSubquotients
import ClassicalFPP.SectionSixPairSubquotient

/-! Dominant representatives and the real infinitesimal character of a subquotient. -/

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

open LieAlgebra Module
variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]

/-- Passing to a dominant representative preserves the character also
when the parameter belongs to a wall. -/
theorem dominant_character_of_real_weight (C : PositiveCartan g)
    (lam : C.rootSystem.rootSpan ℝ) :
    ∃ Λ : C.DominantRealParameter, Λ.centralCharacter = C.centralCharacter lam := by
  let _ := RootPairing.IsValuedIn.trans C.rootSystem ℝ ℤ
  have pair (x : C.rootSystem.rootSpan ℝ) (i : C.h.root) :
      C.rootSystem.coroot' i x.val = (C.realRootSystem.coroot' i x : ℂ) :=
    (C.rootSystem.restrictScalars_toLinearMap_apply_apply ℝ x
      (C.realRootSystem.coroot i)).symm
  obtain ⟨w, hw⟩ := ClassicalFPP.exists_weyl_of_real_coroots C.rootSystem C.rootBase
    lam.val (Dual.eval ℂ C.h C.positiveElement)
    (fun i hi ↦ (C.rootBase_isPos_iff i).mp (C.rootBase.isPos_of_mem_support hi))
    (by intro i; rw [pair]; exact Complex.ofReal_im _)
  let l := (w.val.weightEquiv C.rootSystem C.rootSystem).toLinearMap.restrictScalars ℝ
  have hl : C.rootSystem.rootSpan ℝ ≤ (C.rootSystem.rootSpan ℝ).comap l := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change w • C.rootSystem.root i ∈ C.rootSystem.rootSpan ℝ
    rw [C.rootSystem.weylGroup_apply_root]
    exact Submodule.subset_span ⟨_, rfl⟩
  let x : C.rootSystem.rootSpan ℝ := ⟨w • lam.val, hl lam.property⟩
  have hx (i) (hi : i ∈ C.simpleRoots) : 0 ≤ C.realRootSystem.coroot' i x := by
    have h : 0 ≤ (C.rootSystem.coroot' i x.val).re := hw i hi
    rwa [pair, Complex.ofReal_re] at h
  exact ⟨⟨x, hx⟩, (C.centralCharacter_eq_iff x.val lam.val).mpr ⟨w, rfl⟩⟩

omit [FiniteDimensional ℂ g] [IsKilling ℂ g] in
/-- A subquotient inherits the whole central character. -/
theorem subquotient_character {A : Type} [CommRing A] [HopfAlgebra ℂ A]
    {P : GKCoordinates A g} [P.Presentation] {Y X : Representations.{0} P}
    {χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g) →ₐ[ℂ] ℂ}
    (hχ : HasInfinitesimalCharacter X.action χ)
    (h : Representations.IsSubquotient Y X) :
    HasInfinitesimalCharacter Y.action χ := by
  obtain ⟨W, i, q, hi, hq⟩ := h
  have hw : HasInfinitesimalCharacter W.action χ := by
    refine hχ.of_injective (Representations.linearMap i) hi (fun u v ↦ ?_)
    let _ := W.envelopingModule
    let _ := X.envelopingModule
    exact (Representations.envelopingLinearMap (Representations.morphism_intertwines i)).map_smul u v
  refine hw.of_surjective (Representations.linearMap q) hq (fun u v ↦ ?_)
  let _ := W.envelopingModule
  let _ := Y.envelopingModule
  exact (Representations.envelopingLinearMap (Representations.morphism_intertwines q)).map_smul u v

end ClassicalFPP.SectionSix
