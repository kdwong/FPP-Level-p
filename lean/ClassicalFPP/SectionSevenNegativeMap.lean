import ClassicalFPP.SectionSevenRootQuotient
import ClassicalFPP.SectionFiveMinusculeQuotient

/-! Restricting a simple highest-weight module to its negative
nilpotent subalgebra. The image of a highest vector may be any
vector satisfying the simple root power relations. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.SectionFive
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2500
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g] [IsKilling ℂ g]
    (C : PositiveCartan g)
local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "P" => positiveRootSubalgebra C.h C.positiveElement
local notation "B" => nonnegativeRootSubalgebra C.h C.positiveElement
local notation "N" => positiveRootSubalgebra C.h (-C.positiveElement)

open TauCeti.UniversalEnvelopingAlgebra
open private ClassicalFPP.SectionFive.cyclic_quotient_map_iff
  from ClassicalFPP.SectionFiveMinusculeQuotient

variable {C} {χ : Module.Dual ℂ C.h}
  {M E : Type} [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M]
  [LieRingModule g M] [LieModule ℂ g M] [LieModule.IsIrreducible ℂ g M]
  [AddCommGroup E] [Module ℂ E] [LieRingModule g E] [LieModule ℂ g E]

theorem negative_map {v : M} (hv : IsHighestWeightVector C.h (P) χ v) (u : E)
    (hpowers : ∀ α : C.h.root, 0 < (α.1 C.positiveElement).re →
      ∀ m : ℕ, χ (IsKilling.coroot α.1) = (m : ℂ) →
        ∀ X ∈ rootSpace C.h (-(α.1 : C.h → ℂ)), (LieModule.toEnd ℂ g E X ^ (m+1)) u = 0) :
    ∃ f : M →ₗ[ℂ] E, f v = u ∧ ∀ X ∈ N, ∀ x, ⁅X, f x⁆ = f ⁅X, x⁆ := by
  obtain ⟨D⟩ := RootQuotient.exists_of_highest (C := C) hv
  let n := N
  let R := UniversalEnvelopingAlgebra ℂ n
  let rel := fun i ↦ (ι (D.F i)) ^ (D.m i + 1)
  let J := Submodule.span R (Set.range rel)
  let _ := asLieRingModule ℂ g D.space
  let _ := asLieModule ℂ g D.space
  obtain ⟨e,he⟩ := D.equivalence hv
  obtain ⟨b, hb, q, hq, hcomp⟩ :=
    exists_verma_root_power_quotient_equiv C.h C.positiveElement C.regular
      C.rootBase C.rootBase_isPos_iff χ D.m D.hm D.hb D.hp D.d D.hd D.hdp D.F
      (fun i ↦ (D.root i).2)
  let r : (R ⧸ J) ≃ₗ[ℂ] M := q.trans e.toLinearEquiv
  have hr : r (J.mkQ 1) = v := by
    change e (q (J.mkQ 1)) = v
    rw [hq, hb, map_one (TauCeti.UniversalEnvelopingAlgebra.map ℂ n.incl), one_smul]
    exact he
  have hc (X : n) (x : R ⧸ J) : r (ι X • x) = ⁅(X : g), r x⁆ := by
    change e (q (ι X • x)) = ⁅(X : g), e (q x)⁆
    rw [hcomp, TauCeti.UniversalEnvelopingAlgebra.map_ι]
    exact e.map_lie (X : g) (q x)
  let _ : Module R E := asModule ℂ n E
  let _ := isScalarTower_asModule ℂ n E
  have hzero (a) (ha : a ∈ Set.range rel) : a • u = 0 := by
    obtain ⟨i,rfl⟩ := ha
    have hpow (k : ℕ) : (ι (D.F i)) ^ k • u =
        (LieModule.toEnd ℂ g E (D.F i : g) ^ k) u := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_smul, ih, asModule_ι_smul, pow_succ', Module.End.mul_apply]
        rfl
    exact (hpow _).trans (hpowers i.val
      ((C.rootBase_isPos_iff i.val).mp (C.rootBase.isPos_of_mem_support i.property))
      _ (D.hm i) _ (D.root i).2)
  obtain ⟨a, ha, _⟩ := (ClassicalFPP.SectionFive.cyclic_quotient_map_iff (Set.range rel) u).mpr hzero
  refine ⟨(a.restrictScalars ℂ).comp r.symm.toLinearMap, ?_, ?_⟩
  · change a (r.symm v) = u
    rw [← hr, r.symm_apply_apply]
    exact ha
  intro X hX x
  obtain ⟨y,rfl⟩ := r.surjective x
  change ⁅X, a (r.symm (r y))⁆ = a (r.symm ⁅X, r y⁆)
  rw [r.symm_apply_apply, ← hc ⟨X,hX⟩, r.symm_apply_apply, map_smul, asModule_ι_smul]
  rfl

end ClassicalFPP.SectionSeven
