import SharedGK.Modules.Basic
import LanglandsLean.AlgebraicGroups.RootData.StandardRootSets
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Module

/-! Positive orthogonal roots and their half-sums for Lemma 6.1. -/

noncomputable section
open Module Langlands.RootData
open scoped Classical BigOperators
set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionSix

abbrev OrthogonalPositivePair (n : ℕ) := Σ i : Fin n, {j : Fin n // i < j} × Bool

def orthogonalRootSign (b : Bool) : ℝ := if b then 1 else -1

def orthogonalPositiveLongRoot {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : Basis (Fin n) ℝ V) (p : OrthogonalPositivePair n) : V :=
  e p.1 + orthogonalRootSign p.2.2 • e p.2.1.val

theorem orthogonalPositiveLongRoot_coordinate
    {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : Basis (Fin n) ℝ V) (p : OrthogonalPositivePair n) (k : Fin n) :
    e.repr (orthogonalPositiveLongRoot e p) k =
      (if p.1 = k then 1 else 0) + orthogonalRootSign p.2.2 *
        (if p.2.1.val = k then 1 else 0) := by
  simp [orthogonalPositiveLongRoot, Finsupp.single_apply]

theorem orthogonalPositiveLongRoot_injective
    {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : Basis (Fin n) ℝ V) : Function.Injective (orthogonalPositiveLongRoot e) := by
  intro x y he
  rcases x with ⟨i, j, b⟩
  rcases y with ⟨k, l, c⟩
  have hi : i = k := by
    rcases lt_trichotomy i k with hik | hik | hki
    · have hj : j.val ≠ i := ne_of_gt j.property
      have hk : k ≠ i := ne_of_gt hik
      have hl : l.val ≠ i := ne_of_gt (hik.trans l.property)
      have hc := congrArg (fun v : V ↦ e.repr v i) he
      simp only [orthogonalPositiveLongRoot_coordinate, if_pos rfl, if_neg hj, if_neg hk,
        if_neg hl, mul_zero, add_zero] at hc
      norm_num at hc
    · exact hik
    · have hi : i ≠ k := ne_of_gt hki
      have hj : j.val ≠ k := ne_of_gt (hki.trans j.property)
      have hl : l.val ≠ k := ne_of_gt l.property
      have hc := congrArg (fun v : V ↦ e.repr v k) he
      simp only [orthogonalPositiveLongRoot_coordinate, if_neg hi, if_neg hj, if_pos rfl,
        if_neg hl, mul_zero, add_zero] at hc
      norm_num at hc
  subst k
  have hj : j = l := by
    apply Subtype.ext
    by_contra hne
    have hi : i ≠ j.val := ne_of_lt j.property
    have hl : l.val ≠ j.val := Ne.symm hne
    have hc := congrArg (fun v : V ↦ e.repr v j.val) he
    simp only [orthogonalPositiveLongRoot_coordinate, if_neg hi, if_pos rfl, if_neg hl,
      mul_one, mul_zero, zero_add, add_zero] at hc
    cases b <;> norm_num [orthogonalRootSign] at hc
  subst l
  have hb : b = c := by
    have hi : i ≠ j.val := ne_of_lt j.property
    have hc := congrArg (fun v : V ↦ e.repr v j.val) he
    simp only [orthogonalPositiveLongRoot_coordinate, if_neg hi, if_pos rfl,
      mul_one, zero_add] at hc
    cases b <;> cases c <;> simp_all [orthogonalRootSign] <;> norm_num at *
  subst c
  rfl

def orthogonalPositiveLongRoots {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : Basis (Fin n) ℝ V) : Finset V :=
  Finset.univ.image (orthogonalPositiveLongRoot e)

def orthogonalLongRho {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : Basis (Fin n) ℝ V) : V :=
  (1 / 2 : ℝ) • ∑ α ∈ orthogonalPositiveLongRoots e, α

theorem orthogonalLongRho_eq
    {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V] (e : Basis (Fin n) ℝ V) :
    orthogonalLongRho e = ∑ i : Fin n, ((n - (i.val + 1) : ℕ) : ℝ) • e i := by
  have hb (i : Fin n) (j : {j : Fin n // i < j}) :
      (∑ b : Bool, orthogonalPositiveLongRoot e ⟨i, j, b⟩) = (2 : ℝ) • e i := by
    simp [Fintype.sum_bool, orthogonalPositiveLongRoot, orthogonalRootSign]
    module
  have hj (i : Fin n) : (∑ j : {j : Fin n // i < j}, (2 : ℝ) • e i) =
      (n - (i.val + 1)) • ((2 : ℝ) • e i) := by
    have he : (∑ j ∈ Finset.Ioi i, (2 : ℝ) • e i) =
        ∑ j : {j : Fin n // i < j}, (2 : ℝ) • e i :=
      Finset.sum_subtype (Finset.Ioi i) (by intro j; exact Finset.mem_Ioi) _
    rw [← he]
    simp [Fin.card_Ioi, Nat.sub_sub, Nat.add_comm]
  unfold orthogonalLongRho orthogonalPositiveLongRoots
  rw [Finset.sum_image (fun x _ y _ he ↦ orthogonalPositiveLongRoot_injective e he)]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, hb, hj]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
  congr 1
  ring

def orthogonalPositiveShortRoots {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : Basis (Fin n) ℝ V) : Finset V := Finset.univ.image e

theorem orthogonal_short_long_disjoint
    {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V] (e : Basis (Fin n) ℝ V) :
    Disjoint (orthogonalPositiveShortRoots e) (orthogonalPositiveLongRoots e) := by
  apply Finset.disjoint_left.mpr
  intro v hv hs
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hs
  rcases p with ⟨j, k, b⟩
  by_cases hij : i = j
  · subst j
    have hi : i ≠ k.val := ne_of_lt k.property
    have he := congrArg (fun v : V ↦ e.repr v k.val) hp
    simp only [orthogonalPositiveLongRoot_coordinate, if_neg hi, if_pos rfl,
      zero_add, mul_one, Basis.repr_self, Finsupp.single_apply, if_neg hi] at he
    cases b <;> norm_num [orthogonalRootSign] at he
  · have hj : k.val ≠ j := ne_of_gt k.property
    have he := congrArg (fun v : V ↦ e.repr v j) hp
    simp only [orthogonalPositiveLongRoot_coordinate, if_pos rfl, if_neg hj,
      mul_zero, add_zero, Basis.repr_self, Finsupp.single_apply, if_neg hij] at he
    norm_num at he

def orthogonalShortLongRho {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : Basis (Fin n) ℝ V) : V :=
  (1 / 2 : ℝ) • ∑ α ∈ orthogonalPositiveShortRoots e ∪ orthogonalPositiveLongRoots e, α

theorem orthogonalShortLongRho_eq
    {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V] (e : Basis (Fin n) ℝ V) :
    orthogonalShortLongRho e =
      ∑ i : Fin n, (((n - (i.val + 1) : ℕ) : ℝ) + 1 / 2) • e i := by
  unfold orthogonalShortLongRho
  rw [Finset.sum_union (orthogonal_short_long_disjoint e), smul_add]
  change (1 / 2 : ℝ) • (∑ α ∈ Finset.univ.image e, α) + orthogonalLongRho e = _
  rw [Finset.sum_image (fun i _ j _ he ↦ e.injective he), orthogonalLongRho_eq,
    Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← add_smul]
  congr 1
  ring

end ClassicalFPP.SectionSix
