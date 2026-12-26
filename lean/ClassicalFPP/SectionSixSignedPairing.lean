import ClassicalFPP.SectionSixComplexCoroots

/-! Signed coordinates and the coroots of the full orthogonal root system. -/

noncomputable section
open Module
set_option autoImplicit false
namespace ClassicalFPP.SectionSix

/-- A simultaneous choice of sign for an axis and its coordinate. -/
def withSign {V : Type*} [Neg V] (s : Bool) (x : V) := if s then -x else x

@[simp] theorem withSign_not {V : Type*} [AddGroup V] (s : Bool) (x : V) :
    withSign (!s) x = -withSign s x := by cases s <;> simp [withSign]

@[simp] theorem abs_withSign (s : Bool) (x : ℝ) : |withSign s x| = |x| := by
  cases s <;> simp [withSign]

variable {J I M N : Type*} [Finite J] [Fintype I] [DecidableEq I]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  (R : RootPairing J ℂ M N) [R.IsRootSystem] (x : M)

/-- The vector β is a root whose coroot takes the real value t at x. -/
def RootValue (β : M) (t : ℝ) : Prop :=
  ∃ i, R.root i = β ∧ (R.coroot' i x).re = t

omit [Finite J] [R.IsRootSystem] in
theorem RootValue.neg {β : M} {t : ℝ} (h : RootValue R x β t) :
    RootValue R x (-β) (-t) := by
  let _ := R.indexNeg
  obtain ⟨i, rfl, rfl⟩ := h
  refine ⟨-i, R.root_eq_neg_iff.mpr rfl, ?_⟩
  change (R.toLinearMap x (R.coroot (-i))).re = - (R.toLinearMap x (R.coroot i)).re
  rw [show R.coroot (-i) = -R.coroot i from R.coroot_eq_neg_iff.mpr rfl,
    map_neg, Complex.neg_re]

variable {E : Type*} (e : Basis I ℂ M)
  (he : Set.range R.root = compactRowCoordinateRoots E e)
include he

theorem signed_short_value (hE : Nonempty E) (i : I) (s : Bool) :
    RootValue R x (withSign s (e i)) (2 * withSign s (e.repr x i).re) := by
  have h : RootValue R x (e i) (2 * (e.repr x i).re) := by
    have hmem : e i ∈ Set.range R.root := he.symm ▸
      (show e i ∈ compactRowCoordinateRoots E e from
        ⟨e.ne_zero i, Or.inl ⟨hE, i, Or.inl rfl⟩⟩)
    obtain ⟨β, hβ⟩ := hmem
    refine ⟨β, hβ, ?_⟩
    rw [complex_orthogonal_short_corootFunctional R E e he β i hβ]
    simp [Basis.coord_apply, two_smul, two_mul]
  cases s
  · exact h
  simpa [withSign] using h.neg R x

theorem signed_long_value (i j : I) (hij : i ≠ j) (s t : Bool) :
    RootValue R x (withSign s (e i) - withSign t (e j))
      (withSign s (e.repr x i).re - withSign t (e.repr x j).re) := by
  have hdiff : RootValue R x (e i - e j) ((e.repr x i).re - (e.repr x j).re) := by
    have hmem : e i - e j ∈ Set.range R.root := by
      rw [he]
      exact ⟨sub_ne_zero.mpr (e.injective.ne hij), Or.inr ⟨i, j, hij, Or.inl rfl⟩⟩
    obtain ⟨β, hβ⟩ := hmem
    refine ⟨β, hβ, ?_⟩
    rw [complex_orthogonal_difference_corootFunctional R E e he β i j hij hβ]
    simp [Basis.coord_apply]
  have hsum : RootValue R x (e i + e j) ((e.repr x i).re + (e.repr x j).re) := by
    have hmem : e i + e j ∈ Set.range R.root := by
      rw [he]
      refine ⟨?_, Or.inr ⟨i, j, hij, Or.inr (Or.inl rfl)⟩⟩
      intro hz
      have h := congrArg (fun w ↦ e.repr w i) hz
      simp [hij] at h
    obtain ⟨β, hβ⟩ := hmem
    refine ⟨β, hβ, ?_⟩
    rw [complex_orthogonal_sum_corootFunctional R E e he β i j hij hβ]
    simp [Basis.coord_apply]
  cases s <;> cases t
  · exact hdiff
  · simpa [withSign] using hsum
  · simpa [withSign, sub_eq_add_neg, add_comm] using hsum.neg R x
  · simpa [withSign, sub_eq_add_neg, add_comm] using hdiff.neg R x

end ClassicalFPP.SectionSix
