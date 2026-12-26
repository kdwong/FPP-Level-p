import ClassicalFPP.SectionSevenOrientation
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Data.Sign.Basic

/-! The orientation character for general linear groups, and
determinants of permutations of two-dimensional planes. -/

noncomputable section
open Matrix Equiv
open scoped Classical MatrixGroups
set_option autoImplicit false
set_option maxHeartbeats 450000
namespace ClassicalFPP.SectionSeven

variable {n : Type*} [Fintype n] [DecidableEq n]

def realSign : ℝˣ →* ℤˣ :=
  Units.map ((SignType.castHom : SignType →*₀ ℤ).comp
    (signHom : ℝ →*₀ SignType)).toMonoidHom

theorem realSign_pos (x : ℝˣ) : realSign x = 1 ↔ 0 < x.val := by
  rcases lt_or_gt_of_ne x.ne_zero with h | h
  · have hn : realSign x = -1 := by
      apply Units.ext
      change (SignType.sign x.val : ℤ) = -1
      simp [sign_neg h]
    simp [hn, h.not_gt]
  have hp : realSign x = 1 := by
    apply Units.ext
    change (SignType.sign x.val : ℤ) = 1
    simp [sign_pos h]
  exact iff_of_true hp h

/-- The sign of the determinant as a character of the two
components. -/
def detSign : GL n ℝ →* ℤˣ := realSign.comp GeneralLinearGroup.det

theorem detSign_positive (A : GL n ℝ) : detSign A = 1 ↔ 0 < A.val.det :=
  realSign_pos A.det

theorem positive_component : (detSign (n := n)).ker = GLPos n ℝ :=
  SetLike.ext fun A ↦ detSign_positive A

def permutationGL : Perm n →* GL n ℝ :=
  MonoidHom.toHomUnits (Matrix.permMatrixHom (R := ℝ))

theorem determinant_permutation (p : Perm n) : detSign (permutationGL p) = Perm.sign p := by
  apply Units.ext
  change (SignType.sign ((p⁻¹).permMatrix ℝ).det : ℤ) = (Perm.sign p).val
  rw [det_permutation, map_inv, sign_intCast]
  rcases Int.units_eq_one_or (Perm.sign p) with h | h <;> simp [h]

theorem transposition_reflection {i j : n} (h : i ≠ j) :
    Reflection detSign (permutationGL (swap i j)) :=
  ⟨by rw [← map_mul, show swap i j * swap i j = (1 : Perm n) from Equiv.swap_swap i j, map_one],
    by rw [determinant_permutation, Perm.sign_swap h]⟩

theorem plane_permutation_positive (p : Perm n) :
    permutationGL (Equiv.prodCongrRight (fun _ : Fin 2 ↦ p)) ∈ GLPos (Fin 2 × n) ℝ := by
  rw [← positive_component, MonoidHom.mem_ker, determinant_permutation, planePermutation_sign]

variable {ι G : Type*} [Fintype ι] [Group G]

/-- Product blocks with possibly different dimensions. -/
def productSign {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (p : ∀ i, G →* GL (m i) ℝ) : G →* ℤˣ :=
  ∏ i, detSign.comp (p i)

theorem productSign_positive {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (p : ∀ i, G →* GL (m i) ℝ) (x : G) :
    productSign p x = 1 ↔ 0 < ∏ i, (p i x).val.det := by
  have he : productSign p x = realSign (∏ i, (p i x).det) := by
    rw [productSign, MonoidHom.finsetProd_apply, map_prod]
    rfl
  rw [he, realSign_pos]
  change 0 < Units.coeHom ℝ (∏ i, (p i x).det) ↔ _
  rw [map_prod]
  rfl

end ClassicalFPP.SectionSeven
