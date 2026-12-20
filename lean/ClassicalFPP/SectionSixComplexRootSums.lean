import ClassicalFPP.SectionSixRootGeometry
import Mathlib.LinearAlgebra.Complex.Module

/-! Positive orthogonal root sums on a row of a complex Cartan dual basis. -/

noncomputable section
open Module
open scoped Classical BigOperators
set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionSix

def signedPositivePairRoot {n : ℕ} {V : Type*} [AddCommGroup V]
    (e : Fin n → V) (p : OrthogonalPositivePair n) : V :=
  e p.1 + if p.2.2 then e p.2.1.val else -e p.2.1.val

theorem signedPositivePairRoot_sum {n : ℕ} {V : Type*} [AddCommGroup V] (e : Fin n → V) :
    (∑ p : OrthogonalPositivePair n, signedPositivePairRoot e p) =
      ∑ i : Fin n, (n - (i.val + 1)) • (2 • e i) := by
  have hb (i : Fin n) (j : {j : Fin n // i < j}) :
      (∑ b : Bool, signedPositivePairRoot e ⟨i, j, b⟩) = 2 • e i := by
    simp [Fintype.sum_bool, signedPositivePairRoot, two_nsmul]
    abel
  have hj (i : Fin n) : (∑ j : {j : Fin n // i < j}, 2 • e i) =
      (n - (i.val + 1)) • (2 • e i) := by
    have he : (∑ j ∈ Finset.Ioi i, 2 • e i) =
        ∑ j : {j : Fin n // i < j}, 2 • e i :=
      Finset.sum_subtype (Finset.Ioi i) (by intro j; exact Finset.mem_Ioi) _
    rw [← he]
    simp [Fin.card_Ioi, Nat.sub_sub, Nat.add_comm]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, hb, hj]

section Basis

variable {n : ℕ} {ι V : Type*} [AddCommGroup V] [Module ℂ V]
  (e : Basis ι ℂ V) (f : Fin n → ι) (hf : Function.Injective f)

include hf in
theorem signedPositivePairRoot_basis_coordinate (p : OrthogonalPositivePair n) (k : Fin n) :
    e.repr (signedPositivePairRoot (e ∘ f) p) (f k) =
      (if p.1 = k then 1 else 0) +
        if p.2.2 then (if p.2.1.val = k then 1 else 0) else -(if p.2.1.val = k then 1 else 0) := by
  rcases p with ⟨i, j, b⟩
  cases b <;>
    simp [signedPositivePairRoot, Function.comp_apply, Finsupp.single_apply, hf.eq_iff]

include hf in
theorem signedPositivePairRoot_basis_injective :
    Function.Injective (signedPositivePairRoot (e ∘ f)) := by
  intro x y he
  rcases x with ⟨i, j, b⟩
  rcases y with ⟨k, l, c⟩
  have hi : i = k := by
    rcases lt_trichotomy i k with hik | hik | hki
    · have hj : j.val ≠ i := ne_of_gt j.property
      have hk : k ≠ i := ne_of_gt hik
      have hl : l.val ≠ i := ne_of_gt (hik.trans l.property)
      have hc := congrArg (fun v : V ↦ e.repr v (f i)) he
      simp only [signedPositivePairRoot_basis_coordinate e f hf, if_pos rfl, if_neg hj,
        if_neg hk, if_neg hl] at hc
      cases b <;> cases c <;> norm_num at hc
    · exact hik
    · have hi : i ≠ k := ne_of_gt hki
      have hj : j.val ≠ k := ne_of_gt (hki.trans j.property)
      have hl : l.val ≠ k := ne_of_gt l.property
      have hc := congrArg (fun v : V ↦ e.repr v (f k)) he
      simp only [signedPositivePairRoot_basis_coordinate e f hf, if_neg hi, if_neg hj,
        if_pos rfl, if_neg hl] at hc
      cases b <;> cases c <;> norm_num at hc
  subst k
  have hj : j = l := by
    apply Subtype.ext
    by_contra hne
    have hi : i ≠ j.val := ne_of_lt j.property
    have hl : l.val ≠ j.val := Ne.symm hne
    have hc := congrArg (fun v : V ↦ e.repr v (f j.val)) he
    simp only [signedPositivePairRoot_basis_coordinate e f hf, if_neg hi, if_pos rfl,
      if_neg hl] at hc
    cases b <;> cases c <;> norm_num at hc
  subst l
  have hb : b = c := by
    have hi : i ≠ j.val := ne_of_lt j.property
    have hc := congrArg (fun v : V ↦ e.repr v (f j.val)) he
    simp only [signedPositivePairRoot_basis_coordinate e f hf, if_neg hi, if_pos rfl] at hc
    cases b <;> cases c <;> simp_all <;> norm_num at *
  subst c
  rfl

def complexPositiveLongRowRoots : Finset V :=
  Finset.univ.image (signedPositivePairRoot (e ∘ f))

def complexPositiveShortRowRoots : Finset V := Finset.univ.image (e ∘ f)

include hf in
theorem complexPositiveLongRowRoots_halfSum :
    (1 / 2 : ℂ) • ∑ ν ∈ complexPositiveLongRowRoots e f, ν =
      ∑ i : Fin n, ((n - (i.val + 1) : ℕ) : ℂ) • e (f i) := by
  unfold complexPositiveLongRowRoots
  rw [Finset.sum_image (fun x _ y _ he ↦ signedPositivePairRoot_basis_injective e f hf he)]
  rw [signedPositivePairRoot_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul]
  congr 1
  ring

include hf in
theorem complexPositiveShortRowRoots_sum :
    (∑ ν ∈ complexPositiveShortRowRoots e f, ν) = ∑ i : Fin n, e (f i) := by
  unfold complexPositiveShortRowRoots
  exact Finset.sum_image (fun x _ y _ he ↦ hf (e.injective he))

include hf in
theorem complexPositiveShortLongRowRoots_disjoint :
    Disjoint (complexPositiveShortRowRoots e f) (complexPositiveLongRowRoots e f) := by
  rw [Finset.disjoint_left]
  intro ν hν hlong
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hν
  obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hlong
  let A : V →ₗ[ℂ] ℂ := e.constr ℂ (fun _ ↦ 1)
  have he := congrArg A hp
  rcases p with ⟨j, k, b⟩
  cases b <;> norm_num [A, signedPositivePairRoot, Function.comp_apply] at he

include hf in
theorem complexPositiveShortLongRowRoots_halfSum :
    (1 / 2 : ℂ) • ∑ ν ∈ complexPositiveShortRowRoots e f ∪ complexPositiveLongRowRoots e f, ν =
      ∑ i : Fin n, (((n - (i.val + 1) : ℕ) : ℂ) + 1 / 2) • e (f i) := by
  rw [Finset.sum_union (complexPositiveShortLongRowRoots_disjoint e f hf), smul_add,
    complexPositiveLongRowRoots_halfSum e f hf, complexPositiveShortRowRoots_sum e f hf,
    Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← add_smul]
  congr 1
  ring

end Basis
end ClassicalFPP.SectionSix
