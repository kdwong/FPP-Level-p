import ClassicalFPP.ShiftedAlternantSingular
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Generation of the required part of the multiplicity space. -/
noncomputable section
open scoped Classical
open MvPolynomial
namespace ClassicalFPP.ShiftedAlternant
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 2100

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem mem_of_columns {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hn : A.det ≠ 0) (S : Submodule ℂ V) (u : ι → V)
    (hu : ∀ j, ∑ i, A i j • u i ∈ S) (k : ι) : u k ∈ S := by
  have h : ∑ j, A⁻¹ j k • (∑ i, A i j • u i) ∈ S :=
    S.sum_mem fun j _ ↦ S.smul_mem _ (hu j)
  have he : ∑ j, A⁻¹ j k • (∑ i, A i j • u i) = u k := by
    simp only [Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    have h₁ (i : ι) : ∑ j, (A⁻¹ j k * A i j) • u i = (1 : Matrix ι ι ℂ) i k • u i := by
      rw [← Finset.sum_smul,← Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hn),
        Matrix.mul_apply]
      simp only [mul_comm]
    simp only [h₁]
    simp [Matrix.one_apply]
  rwa [he] at h

variable {n : ℕ}
local notation "I" => Fin (n+1)
local notation "J" => Fin (n+2)
local notation "l" => Fin.last n
local notation "m" => Fin.last (n+1)

variable {a : ℝ}

/-- When the end shift and the last exponent are both zero, the
columns generate every indicated vector except possibly the last. -/
theorem mem_of_shorter_columns {F : Matrix J J (MvPolynomial J ℂ)}
    (h : Transitions true a 0 (matrixAt F)) (ha : 0 < a)
    (hd : ∀ i j, (F i j).totalDegree ≤ 2*j.val+1)
    (hn : (shorterMatrix F).det ≠ 0) {x : J → ℝ} (hx : Antitone x) (he : x m = 0)
    (S : Submodule ℂ V) (u : J → V)
    (hu : ∀ j, ∑ i, matrixAt F x i j • u i ∈ S)
    (k : J) (hk : k ≠ m) : u k ∈ S := by
  obtain ⟨t,rfl⟩ : ∃ t : I, t.castSucc = k := by
    refine ⟨⟨k.val,?_⟩,rfl⟩
    have ht := Fin.lt_last_iff_ne_last.mpr hk
    exact ht
  refine mem_of_columns _ (shortened_nonsingular h ha hd hn hx he) S
    (u ∘ Fin.castSucc) (fun j ↦ ?_) t
  have ht := hu j.castSucc
  rw [Fin.sum_univ_castSucc,zero_last_row h he,zero_smul,add_zero] at ht
  exact ht

end ClassicalFPP.ShiftedAlternant
