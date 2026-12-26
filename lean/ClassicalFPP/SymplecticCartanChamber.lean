import ClassicalFPP.SectionFourSymplecticCoroots
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith

/-! A type-C chamber containing a positive coordinate parameter refines its order. -/

noncomputable section

set_option maxHeartbeats 400000

open Module LieAlgebra
open scoped BigOperators

namespace ClassicalFPP

/-- A regular type-C chamber containing a strictly positive coordinate
parameter orders the coordinates positively and refines the parameter order. -/
theorem exists_ordered_symplectic_chamber
    {I L : Type*} [Fintype I] [DecidableEq I]
    [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
    (b : Basis I ℂ (Module.Dual ℂ H))
    (hroots : Set.range (fun α : H.root ↦ α.val.toLinear) =
      SectionFour.symplecticCoordinateRoots b)
    (V S : H) (hregular : ∀ α : H.root, (α.val V).re ≠ 0)
    (hpositive : ∀ i, 0 < (b i S).re)
    (hcompatible : ∀ α : H.root, 0 < (α.val V).re → 0 ≤ (α.val S).re) :
    ∃ e : Fin (Fintype.card I) ≃ I,
      StrictAnti (fun i ↦ (b (e i) V).re) ∧
      (∀ i, 0 < (b i V).re) ∧ Antitone (fun i ↦ (b (e i) S).re) := by
  classical
  have hroot (χ : Module.Dual ℂ H)
      (hχ : χ ∈ SectionFour.symplecticCoordinateRoots b) :
      ∃ α : H.root, α.val.toLinear = χ := by
    rw [← hroots] at hχ
    exact hχ
  have hne (χ : Module.Dual ℂ H)
      (hχ : χ ∈ SectionFour.symplecticCoordinateRoots b) : (χ V).re ≠ 0 := by
    obtain ⟨α, rfl⟩ := hroot χ hχ
    exact hregular α
  have hn (χ : Module.Dual ℂ H)
      (hχ : χ ∈ SectionFour.symplecticCoordinateRoots b)
      (hV : 0 < (χ V).re) : 0 ≤ (χ S).re := by
    obtain ⟨α, rfl⟩ := hroot χ hχ
    exact hcompatible α hV
  have hlong (i : I) : -(b i + b i) ∈ SectionFour.symplecticCoordinateRoots b := by
    refine ⟨Sum.inr i, Sum.inl i, by simp, ?_⟩
    simp [SectionFour.signedCoordinateVector, sub_eq_add_neg]
  have hdiff (i j : I) (hij : i ≠ j) :
      b i - b j ∈ SectionFour.symplecticCoordinateRoots b :=
    ⟨Sum.inl i, Sum.inl j, by simpa using hij, rfl⟩
  have hp (i : I) : 0 < (b i V).re := by
    by_contra h
    have hv := hne _ (hlong i)
    simp only [LinearMap.neg_apply, LinearMap.add_apply, Complex.neg_re, Complex.add_re] at hv
    have hi : (b i V).re < 0 := by
      have hle := le_of_not_gt h
      by_contra hn
      apply hv
      have hge := le_of_not_gt hn
      linarith
    have hn := hn _ (hlong i) (by
      simp only [LinearMap.neg_apply, LinearMap.add_apply, Complex.neg_re, Complex.add_re]
      linarith)
    simp only [LinearMap.neg_apply, LinearMap.add_apply, Complex.neg_re, Complex.add_re] at hn
    have hs := hpositive i
    linarith
  have hinj : Function.Injective (fun i ↦ (b i V).re) := by
    intro i j he
    by_contra hij
    have hv := hne _ (hdiff i j hij)
    simp only [LinearMap.sub_apply, Complex.sub_re, he, sub_self, ne_eq, not_true_eq_false] at hv
  let e₀ : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let f := fun i ↦ (b (e₀ i) V).re
  let e := (Tuple.sort (α := OrderDual ℝ) f).trans e₀
  have hanti : Antitone (fun i ↦ (b (e i) V).re) :=
    Tuple.monotone_sort (α := OrderDual ℝ) f
  have hstrict := hanti.strictAnti_of_injective (hinj.comp e.injective)
  refine ⟨e, hstrict, hp, ?_⟩
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hij
  · exact le_rfl
  · have hd := hn _ (hdiff (e i) (e j) (e.injective.ne hij.ne)) (by
      simpa only [LinearMap.sub_apply, Complex.sub_re, sub_pos] using hstrict hij)
    simpa only [LinearMap.sub_apply, Complex.sub_re, sub_nonneg] using hd

/-- Dominance for an ordered positive type-C chamber forces ordered,
nonnegative coordinate evaluations, including on its walls. -/
theorem symplectic_dominant_coordinates
    {I L : Type*} [Fintype I] [DecidableEq I]
    [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
    (b : Basis I ℂ (Module.Dual ℂ H))
    (hroots : Set.range (fun α : H.root ↦ α.val.toLinear) =
      SectionFour.symplecticCoordinateRoots b)
    {n : ℕ} (e : Fin n ≃ I) (V S : H)
    (horder : StrictAnti (fun i ↦ (b (e i) V).re))
    (hpositive : ∀ i, 0 < (b i V).re)
    (hdominant : ∀ α : H.root, 0 < (α.val V).re → 0 ≤ (α.val S).re) :
    Antitone (fun i ↦ (b (e i) S).re) ∧ ∀ i, 0 ≤ (b i S).re := by
  have hn (χ : Module.Dual ℂ H)
      (hχ : χ ∈ SectionFour.symplecticCoordinateRoots b)
      (hV : 0 < (χ V).re) : 0 ≤ (χ S).re := by
    rw [← hroots] at hχ
    obtain ⟨α, rfl⟩ := hχ
    exact hdominant α hV
  constructor
  · intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hij
    · exact le_rfl
    · have hd : b (e i) - b (e j) ∈ SectionFour.symplecticCoordinateRoots b :=
        ⟨Sum.inl (e i), Sum.inl (e j), by simpa using e.injective.ne hij.ne, rfl⟩
      have hs := hn _ hd (by
        simpa only [LinearMap.sub_apply, Complex.sub_re, sub_pos] using horder hij)
      simpa only [LinearMap.sub_apply, Complex.sub_re, sub_nonneg] using hs
  · intro i
    have hl : b i + b i ∈ SectionFour.symplecticCoordinateRoots b := by
      refine ⟨Sum.inl i, Sum.inr i, by simp, ?_⟩
      simp [SectionFour.signedCoordinateVector, sub_eq_add_neg]
    have hs := hn _ hl (by
      simp only [LinearMap.add_apply, Complex.add_re]
      exact add_pos (hpositive i) (hpositive i))
    simp only [LinearMap.add_apply, Complex.add_re] at hs
    linarith

end ClassicalFPP
