import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneLeadingDetection
import ClassicalFPP.SectionSevenRestriction

/-! Detection on a one-dimensional root space of a compact Cartan subalgebra. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
open ClassicalFPP.RationalComodule TauCeti.Comodule
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 560000

namespace ClassicalFPP.SectionSeven.LeadingTerm
open SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g K : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  [ρ : P.pairCoordinates.Presentation] {D : CompactWeightData P}
  {B : Type} [CommRing B] [HopfAlgebra ℂ B] {Q : ProperThetaStableParabolic P B}
  (C : BottomLayerCartan D Q)
local notation "G" => ℂ ⊗[ℝ] g

include C in
theorem visible_of_rank (hr : finrank ℂ D.h = finrank ℂ Q.C.h)
    (ν δ : Dual ℂ D.h) (ζ : Dual ℂ (G)) (hν : ν ≠ 0)
    (hδ : 0 < (δ D.positiveElement).re)
    (ω : G) (Y : P.k)
    (hω : ∀ X : D.h, ⁅(X : P.k).val,ω⁆ = ν X • ω)
    (hY : ∀ X : D.h, ⁅(X : P.k),Y⁆ = -(δ X) • Y)
    (hz : ζ ⁅Y.val,ω⁆ ≠ 0) : Visible D ν ζ := by
  have hi : Function.Injective C.includeCompact := by
    intro a b h
    exact Subtype.ext (Subtype.ext ((C.include_eq a).symm.trans
      ((congrArg Subtype.val h).trans (C.include_eq b))))
  let e := LinearEquiv.ofBijective C.includeCompact
    ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mp hi⟩
  let χ := ν.comp e.symm.toLinearMap
  have hχ (X : D.h) : χ (e X) = ν X := by simp [χ]
  have hm (x : G) (hx : ∀ X : D.h, ⁅(X : P.k).val,x⁆ = ν X • x) :
      x ∈ rootSpace Q.C.h (χ : Q.C.h → ℂ) := by
    apply LieModule.weightSpace_le_genWeightSpace (G) χ
    refine (LieModule.mem_weightSpace _ _).mpr ?_
    intro X
    obtain ⟨T,rfl⟩ := e.surjective X
    change ⁅(C.includeCompact T).val,x⁆ = χ (e T) • x
    rw [hχ,C.include_eq,hx]
  let f := ζ.comp (LieAlgebra.ad ℂ (G) Y.val)
  change f ω ≠ 0 at hz
  have hw : ω ≠ 0 := fun h ↦ hz ((congrArg f h).trans f.map_zero)
  have hp : rootSpace Q.C.h (χ : Q.C.h → ℂ) ≠ ⊥ := by
    intro h
    have hh := hm ω hω
    rw [h] at hh
    exact hw hh
  let α : LieModule.Weight ℂ Q.C.h (G) := ⟨χ,hp⟩
  have ha : α.IsNonZero := by
    intro h
    exact hν (LinearMap.ext fun X ↦ (hχ X).symm.trans (congrFun h (e X)))
  have hy : Y ∈ positiveRootSubalgebra D.h (-D.positiveElement) := by
    have hd : 0 < ((-δ) (-D.positiveElement)).re := by simpa using hδ
    exact LieSubmodule.mem_iSup_of_mem (-δ) (LieSubmodule.mem_iSup_of_mem hd
      (LieModule.weightSpace_le_genWeightSpace P.k (-δ : Dual ℂ D.h)
        ((LieModule.mem_weightSpace _ _).mpr hY)))
  intro z hz₀ ht
  obtain ⟨a,he⟩ := exists_smul_eq_of_finrank_eq_one (IsKilling.finrank_rootSpace_eq_one α ha)
    (x := ⟨ω,hm ω hω⟩) (fun h ↦ hw (congrArg Subtype.val h)) ⟨z,hm z ht⟩
  have he' : a • ω = z := congrArg Subtype.val he
  have hn : a ≠ 0 := by rintro rfl; simp [← he'] at hz₀
  refine ⟨⟨Y,hy⟩,?_⟩
  change f z ≠ 0
  rw [← he',map_smul,smul_eq_mul]
  exact mul_ne_zero hn hz

#print axioms visible_of_rank
end ClassicalFPP.SectionSeven.LeadingTerm
