import ClassicalFPP.SectionSevenChamber
import ClassicalFPP.SectionSixComplexCoroots
import LanglandsLean.RepresentationTheory.RealCoveringGroups.WeylWeightMultiplicity

/-! The two-coordinate reflections in an actual finite-dimensional
module of type D. The root and weight spaces are over the complex numbers. -/

noncomputable section
open Module LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven

variable {r : ℕ} {M N : Type*} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N]

/-- Weights on the doubled lattice. -/
def halfRow (e : Basis (Fin r) ℂ M) (v : Fin r → ℤ) : M :=
  e.equivFun.symm (fun i ↦ (v i : ℂ) / 2)

@[simp] theorem halfRow_repr (e : Basis (Fin r) ℂ M) (v : Fin r → ℤ) (i : Fin r) :
    e.repr (halfRow e v) i = (v i : ℂ) / 2 := by
  change e.equivFun (e.equivFun.symm _) i = _
  rw [LinearEquiv.apply_symm_apply]

theorem halfRow_injective (e : Basis (Fin r) ℂ M) : Function.Injective (halfRow e) := by
  intro v w h
  funext i
  have := congrArg (fun x ↦ e.repr x i) h
  simp only [halfRow_repr, div_left_inj' (show (2 : ℂ) ≠ 0 by norm_num)] at this
  exact_mod_cast this

theorem typeD_reflect {J : Type*} [Finite J] (R : RootPairing J ℂ M N) [R.IsRootSystem]
    (e : Basis (Fin r) ℂ M) (roots : Set.range R.root = compactRowCoordinateRoots (Fin 0) e)
    (w : Fin r → ℤ) {i j : Fin r} (hij : i < j) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ∃ a : J, R.reflection a (halfRow e w) = halfRow e (reflectPair i j s w) := by
  have diff : e i - e j ≠ 0 := sub_ne_zero.mpr (e.injective.ne hij.ne)
  have add : e i + e j ≠ 0 := by
    intro he
    have := congrArg (fun x ↦ e.repr x i) he
    simp [hij.ne] at this
  rcases hs with rfl | rfl
  · obtain ⟨a, ha⟩ := (show e i - e j ∈ Set.range R.root from roots.symm ▸
      (show e i - e j ∈ compactRowCoordinateRoots (Fin 0) e from
        ⟨diff, .inr ⟨i, j, hij.ne, .inl rfl⟩⟩))
    refine ⟨a, ?_⟩
    rw [R.reflection_apply, complex_orthogonal_difference_corootFunctional R (Fin 0) e
      roots a i j hij.ne ha, ha]
    apply e.ext_elem_iff.mpr
    intro k
    by_cases hi : k = i
    · subst k
      simp [Basis.coord_apply, reflectPair, hij.ne]
    by_cases hj : k = j
    · subst k
      simp [Basis.coord_apply, reflectPair, hij.ne']
    simp [Basis.coord_apply, reflectPair, hi, hj]
  obtain ⟨a, ha⟩ := (show e i + e j ∈ Set.range R.root from roots.symm ▸
    (show e i + e j ∈ compactRowCoordinateRoots (Fin 0) e from
      ⟨add, .inr ⟨i, j, hij.ne, .inr (.inl rfl)⟩⟩))
  refine ⟨a, ?_⟩
  rw [R.reflection_apply, complex_orthogonal_sum_corootFunctional R (Fin 0) e
    roots a i j hij.ne ha, ha]
  apply e.ext_elem_iff.mpr
  intro k
  by_cases hi : k = i
  · subst k
    simp [Basis.coord_apply, reflectPair, hij.ne]; ring
  by_cases hj : k = j
  · subst k
    simp [Basis.coord_apply, reflectPair, hij.ne']; ring
  simp [Basis.coord_apply, reflectPair, hi, hj]

section
variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g] [IsKilling ℂ g]
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]
    (e : Basis (Fin r) ℂ (Dual ℂ h))
    (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]

def WeightOccurs (w : Fin r → ℤ) : Prop :=
  LieModule.weightSpace V (fun Y : h ↦ halfRow e w Y) ≠ ⊥

variable [Module.Finite ℂ V]

theorem typeD_multiplicity (b : (IsKilling.rootSystem h).Base)
    (roots : Set.range (IsKilling.rootSystem h).root = compactRowCoordinateRoots (Fin 0) e)
    (w : Fin r → ℤ) {i j : Fin r} (hij : i < j) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    finrank ℂ (LieModule.weightSpace V (fun Y : h ↦ halfRow e w Y)) =
    finrank ℂ (LieModule.weightSpace V (fun Y : h ↦ halfRow e (reflectPair i j s w) Y)) := by
  obtain ⟨a, ha⟩ := typeD_reflect (IsKilling.rootSystem h) e roots w hij hs
  rw [← ha]
  exact finrank_weightSpace_weyl_invariant h b
    (RootPairing.weylGroup.ofIdx (IsKilling.rootSystem h) a) (halfRow e w)

theorem typeD_stable (b : (IsKilling.rootSystem h).Base)
    (roots : Set.range (IsKilling.rootSystem h).root = compactRowCoordinateRoots (Fin 0) e)
    (w : Fin r → ℤ) (hw : WeightOccurs h e V w) (i j : Fin r) (hij : i < j)
    (s : ℤ) (hs : s = 1 ∨ s = -1) : WeightOccurs h e V (reflectPair i j s w) := by
  unfold WeightOccurs at hw ⊢
  rw [← LieSubmodule.nontrivial_iff_ne_bot, ← finrank_pos_iff_of_free ℂ,
    ← typeD_multiplicity h e V b roots w hij hs, finrank_pos_iff_of_free ℂ,
    LieSubmodule.nontrivial_iff_ne_bot]
  exact hw

end
end ClassicalFPP.SectionSeven
