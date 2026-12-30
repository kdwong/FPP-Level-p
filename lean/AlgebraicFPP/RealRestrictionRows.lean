import SharedGK.Modules.Basic
import ClassicalFPP.SectionNineRestrictionRows

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace SectionNine.TypeBD
open Rows
variable {N n : ℕ} {odd : Bool} {μ τ : Fin N → ℕ}

/-- A short partition is recovered by adding zero entries to its
restriction to the planes. -/
theorem row_of_short (hN : N = 2*n + odd.toNat) (hle : n ≤ N)
    (hm : Admissible N μ) (hs : column μ 1 ≤ n) (a : Fin N) :
    μ a = if ha : a.val < n then restrictRow hle μ ⟨a.val,ha⟩ else 0 := by
  have hx := below_column hm.1 1 a
  have ht : length μ = column μ 1 := by unfold length; omega
  split
  next h =>
    have he : Fin.castLE hle (⟨a.val,h⟩ : Fin n) = a := rfl
    simp only [restrictRow,he,ht]
    split <;> omega
  next => omega

theorem restrictRow_injective (hN : N = 2*n + odd.toNat) (hle : n ≤ N)
    (hm : Admissible N μ) (ht : Admissible N τ)
    (hμ : column μ 1 ≤ n) (hτ : column τ 1 ≤ n)
    (he : restrictRow hle μ = restrictRow hle τ) : μ = τ := by
  funext a
  exact (row_of_short hN hle hm hμ a).trans (by rw [he]; exact (row_of_short hN hle ht hτ a).symm)

/-- A prescribed short partition and its determinant complement
are the only possible labels with the given restricted row. -/
theorem restrictRow_fibre (hN : N = 2*n + odd.toNat) (hle : n ≤ N)
    (hm : Admissible N μ) (ht : Admissible N τ) (hμ : column μ 1 ≤ n)
    (he : restrictRow hle μ = restrictRow hle τ) : τ = μ ∨ τ = complement μ := by
  by_cases h : column τ 1 ≤ n
  · exact Or.inl (restrictRow_injective hN hle hm ht hμ h he).symm
  have hc : column (complement τ) 1 ≤ n := by
    rw [ht.complement_column]
    cases odd <;> simp at hN <;> omega
  have e := restrictRow_injective hN hle hm ht.complemented hμ hc
    (he.trans (restrict_complement hle ht).symm)
  exact Or.inr (by rw [e,ht.complement_twice])

end SectionNine.TypeBD
end ClassicalFPP
