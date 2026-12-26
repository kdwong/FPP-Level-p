import ClassicalFPP.SectionSevenTypeD
import ClassicalFPP.SectionSevenPrefix
import LanglandsLean.RepresentationTheory.RealCoveringGroups.HighestWeightLowering
import LanglandsLean.RepresentationTheory.RealCoveringGroups.HighestWeightVector
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootTriangularDecomposition

/-! The subset inequality for weights of an irreducible module with
the standard type D root coordinates. -/

noncomputable section
open Module LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven

variable {r : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]

def testForm (e : Basis (Fin r) ℂ M) (t : Fin r → ℤ) : Dual ℂ M :=
  ∑ i, (t i : ℂ) • e.coord i

theorem testForm_basis (e : Basis (Fin r) ℂ M) (t : Fin r → ℤ) (i : Fin r) :
    testForm e t (e i) = t i := by
  simp [testForm, LinearMap.sum_apply, Basis.coord_apply, Finsupp.single_apply]

theorem testForm_halfRow (e : Basis (Fin r) ℂ M) (t w : Fin r → ℤ) :
    (testForm e t (halfRow e w)).re = (pairing t w : ℝ) / 2 := by
  simp only [testForm, LinearMap.sum_apply, LinearMap.smul_apply, Basis.coord_apply,
    halfRow_repr, smul_eq_mul, pairing, Int.cast_sum, Int.cast_mul,
    Complex.re_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_div_assoc]
  simp

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g] [IsKilling ℂ g]
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]
    (e : Basis (Fin r) ℂ (Dual ℂ h)) (H : h)

structure StandardD : Prop where
  roots : Set.range (IsKilling.rootSystem h).root = compactRowCoordinateRoots (Fin 0) e
  positive : ∀ i, 0 < (e i H).re
  ordered : StrictAnti fun i ↦ (e i H).re

namespace StandardD
variable {h e H} (D : StandardD h e H)

include D in
theorem root_coordinates {a : Dual ℂ h} (ha : rootSpace h (a : h → ℂ) ≠ ⊥) (hz : a ≠ 0) :
    ∃ i j, i ≠ j ∧ (a = e i - e j ∨ a = e i + e j ∨ a = -(e i + e j)) := by
  let aw : LieModule.Weight ℂ h g := ⟨a, ha⟩
  let γ : h.root := ⟨aw, by simpa [LieSubalgebra.root] using
    (show aw.IsNonZero from fun he ↦ hz (DFunLike.coe_injective he))⟩
  have hm : a ∈ compactRowCoordinateRoots (Fin 0) e := D.roots ▸ Set.mem_range_self γ
  exact hm.2.resolve_left (fun hn ↦ isEmptyElim hn.1.some)

include D in
theorem regular (a : Dual ℂ h) (ha : rootSpace h (a : h → ℂ) ≠ ⊥)
    (hz : (a H).re = 0) : a = 0 := by
  by_contra hn
  obtain ⟨i, j, hij, rfl | rfl | rfl⟩ := D.root_coordinates ha hn
  · simp only [LinearMap.sub_apply, Complex.sub_re, sub_eq_zero] at hz
    exact hij (D.ordered.injective hz)
  all_goals
    simp only [LinearMap.neg_apply, LinearMap.add_apply, Complex.add_re, Complex.neg_re] at hz
    linarith [D.positive i, D.positive j]

include D in
theorem negative_nonpos {t : Fin r → ℤ} (ht : DDominant t)
    (a : Dual ℂ h) (ha : rootSpace h (a : h → ℂ) ≠ ⊥) (hn : (a H).re < 0) :
    (testForm e t a).re ≤ 0 := by
  have hz : a ≠ 0 := fun eq ↦ by simp [eq] at hn
  obtain ⟨i, j, hij, rfl | rfl | rfl⟩ := D.root_coordinates ha hz
  · simp only [LinearMap.sub_apply, Complex.sub_re, sub_neg] at hn
    have hji : j < i := lt_of_not_ge fun h ↦ hn.not_ge (D.ordered.antitone h)
    simp only [map_sub, testForm_basis, Complex.sub_re, Complex.intCast_re, sub_nonpos]
    exact_mod_cast (show t i ≤ t j by simpa using ht j i hji 1 (.inl rfl))
  · simp only [LinearMap.add_apply, Complex.add_re] at hn
    linarith [D.positive i, D.positive j]
  have he : 0 ≤ t i + t j := by
    rcases hij.lt_or_gt with h | h
    · linarith [ht i j h (-1) (.inr rfl)]
    linarith [ht j i h (-1) (.inr rfl)]
  simp only [map_neg, map_add, testForm_basis, Complex.neg_re, Complex.add_re,
    Complex.intCast_re, neg_nonpos]
  exact_mod_cast he

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
  [LieModule.IsIrreducible ℂ g V] {lam : Fin r → ℤ} {v : V}
  (hv : IsHighestWeightVector h (positiveRootSubalgebra h H) (halfRow e lam) v)

include D hv in
/-- Pairing with a dominant functional decreases under subtraction
of any sum of positive roots. -/
theorem upper (w : Fin r → ℤ) (hw : WeightOccurs h e V w) (t : Fin r → ℤ)
    (ht : DDominant t) : pairing t w ≤ pairing t lam := by
  let J := {a : Dual ℂ h // rootSpace h (a : h → ℂ) ≠ ⊥ ∧ (a H).re < 0}
  let f : J → Dual ℂ h := fun a ↦ -a.val
  have hn : (positiveRootSubalgebra h (-H)).toSubmodule ≤
      ⨆ j, (LieModule.weightSpace g (fun Y : h ↦ -(f j Y))).toSubmodule := by
    change (⨆ a : Dual ℂ h, ⨆ (_ : 0 < (a (-H)).re),
      rootSpace h (a : h → ℂ)).toSubmodule ≤ _
    simp only [LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun a ↦ iSup_le fun ha x hx ↦ ?_
    by_cases h₀ : rootSpace h (a : h → ℂ) = ⊥
    · have hh : x ∈ rootSpace h (a : h → ℂ) := hx
      rw [h₀] at hh
      exact (show x = 0 from hh) ▸ Submodule.zero_mem _
    let j : J := ⟨a, h₀, by simpa using ha⟩
    apply Submodule.mem_iSup_of_mem j
    apply (LieModule.mem_weightSpace _ _).mpr
    intro Y
    change ⁅Y.val, x⁆ = -(-a Y) • x
    rw [neg_neg]
    exact IsKilling.lie_eq_smul_of_mem_rootSpace hx Y
  have hm := highestWeight_sub_weight_mem_closure_of_annihilated_positive h
    (positiveRootSubalgebra h (-H)) (positiveRootSubalgebra h H) (nonnegativeRootSubalgebra h H)
    (negative_sup_nonnegative_rootSubalgebra_eq_top h H)
    (nonnegative_rootSubalgebra_eq_cartan_sup_positive h H D.regular)
    f hn _ v hv.1 hv.2.1 hv.2.2 (halfRow e w) hw
  let S : AddSubmonoid (Dual ℂ h) :=
    { carrier := {a | 0 ≤ (testForm e t a).re}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy ↦ by
        change 0 ≤ (testForm e t (x + y)).re
        rw [map_add, Complex.add_re]
        exact add_nonneg hx hy }
  have hS : AddSubmonoid.closure (Set.range f) ≤ S := by
    apply AddSubmonoid.closure_le.mpr
    rintro _ ⟨j, rfl⟩
    change 0 ≤ (testForm e t (-j.val)).re
    rw [map_neg, Complex.neg_re, neg_nonneg]
    exact D.negative_nonpos ht _ j.property.1 j.property.2
  have hb : 0 ≤ (testForm e t (halfRow e lam - halfRow e w)).re := hS hm
  rw [map_sub, Complex.sub_re, testForm_halfRow, testForm_halfRow] at hb
  exact_mod_cast (show (pairing t w : ℝ) ≤ pairing t lam by linarith)

include D hv in
theorem diagram [Module.Finite ℂ V] (b : (IsKilling.rootSystem h).Base) :
    Diagram lam (WeightOccurs h e V) :=
  ⟨typeD_stable h e V b D.roots, D.upper hv⟩

end StandardD
end ClassicalFPP.SectionSeven
