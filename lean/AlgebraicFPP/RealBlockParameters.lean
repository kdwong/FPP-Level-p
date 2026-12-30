import SharedGK.Modules.Basic
import AlgebraicFPP.RealInducedSymmetry

noncomputable section
set_option autoImplicit false
namespace ClassicalFPP.SectionNine
open Rows

/-- The degree is zero or one for a character, and at least two
for a relative discrete series of a real plane. The second coordinate
is the real exponent, in the normalization of (25). -/
def realBlockParameters {N : ℕ} (μ : Fin N → ℕ) (u : Fin (N - column μ 2) → ℝ) :
    Multiset (ℕ × ℝ) :=
  Finset.univ.val.map fun i ↦ (realDegrees μ i, u i)

/-- Tensoring with the determinant sign exchanges the one-dimensional
parities and leaves the parameters on the real planes unchanged. -/
def determinantParameter (p : ℕ × ℝ) : ℕ × ℝ :=
  (Equiv.swap 0 1 p.1, p.2)

theorem determinantParameter_plane (k : ℕ) (h : 2 ≤ k) (x : ℝ) :
    determinantParameter (k,x) = (k,x) := by
  exact Prod.ext (Equiv.swap_apply_of_ne_of_ne (by omega : k ≠ 0) (by omega : k ≠ 1)) rfl

/-- Equality of the parameters, with multiplicities, implies equality
of the multisets of even and odd real exponents. -/
theorem residual_lists_of_determinant {N : ℕ} (μ : Fin N → ℕ)
    (u : Fin (N - column μ 2) → ℝ)
    (h : realBlockParameters μ u = (realBlockParameters μ u).map determinantParameter) :
    residualExponents μ u 0 = residualExponents μ u 1 := by
  have eq := congrArg (fun s : Multiset (ℕ × ℝ) ↦
    (s.filter fun p ↦ p.1 = 0).map Prod.snd) h
  have hex (k : ℕ) : Equiv.swap 0 1 k = 0 ↔ k = 1 := by
    rw [← (Equiv.swap 0 1).injective.eq_iff (a := k) (b := 1), Equiv.swap_apply_right]
  simpa only [realBlockParameters, residualExponents, Multiset.filter_map,
    Multiset.map_map, Function.comp_def, determinantParameter, hex, Finset.filter_val] using eq

end ClassicalFPP.SectionNine
