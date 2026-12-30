import SharedGK.Modules.Basic
import AlgebraicFPP.RealEqualDegrees
import AlgebraicFPP.RealBlockParameters

noncomputable section
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionNine
open Rows

variable {N : ℕ} {μ : Fin N → ℕ} {u : Fin (N - column μ 2) → ℝ}

open TypeBD
variable {n : ℕ}

/-- A plane of degree one has two real characters of opposite parities,
with the same exponent. A plane of degree at least two has just one
relative discrete series parameter. -/
def planeBlockParameters (ℓ : Fin n → ℕ) (v : Fin n → ℝ) : Multiset (ℕ × ℝ) :=
  (Finset.univ.val.map fun i ↦ (ℓ i,v i)) +
    (Finset.univ.val.map fun i : {k // ℓ k = 1} ↦ ((0 : ℕ),v i.val))

/-- Equality of the residual lists produces the entire standard parameter
of a family of planes, including the multiplicities of repeated exponents. -/
theorem paired_plane_parameters (hm : Admissible N μ) (hn : N = 2*n)
    (hle : n ≤ N) (h : residualExponents μ u 0 = residualExponents μ u 1) :
    (∀ i, 0 < restrictRow hle μ i) ∧
    ∃ v, realBlockParameters μ u = planeBlockParameters (restrictRow hle μ) v := by
  obtain ⟨e,f,he,hf⟩ := real_paired_planes hm hn hle h
  refine ⟨fun i ↦ (he i) ▸ (e i).property, fun i ↦ u (e i).val, ?_⟩
  have hsum : (Finset.univ.filter fun i ↦ 0 < realDegrees μ i).val +
      (Finset.univ.filter fun i ↦ realDegrees μ i = 0).val = Finset.univ.val := by
    have hz (x : ℕ) : x ≤ 0 ↔ x = 0 := by omega
    simpa only [Finset.filter_val,not_lt,hz] using
      Multiset.filter_add_not (fun i ↦ 0 < realDegrees μ i) Finset.univ.val
  unfold realBlockParameters planeBlockParameters
  conv_lhs => rw [← hsum, Multiset.map_add]
  congr 1
  · rw [← Finset.univ_val_map_subtype_restrict]
    conv_lhs => rw [← Multiset.map_univ_val_equiv e, Multiset.map_map]
    exact Multiset.map_congr rfl fun i _ ↦ Prod.ext (he i) rfl
  · rw [← Finset.univ_val_map_subtype_restrict]
    conv_lhs => rw [← Multiset.map_univ_val_equiv f, Multiset.map_map]
    exact Multiset.map_congr rfl fun i _ ↦ Prod.ext (f i).property (hf i)

end ClassicalFPP.SectionNine
