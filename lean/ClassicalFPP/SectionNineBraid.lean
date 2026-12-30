import ClassicalFPP.SectionNineSimple

/-! The braid relations for the normalized rank-one operators of Lemma 9.1.
The computation takes place on the whole real multiplicity space. -/

noncomputable section
namespace ClassicalFPP.SectionNine
open RankOneTransition
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace ExchangeRelations
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {R S : Module.End ℝ V} {d x y : ℝ}

private def numerator (R : Module.End ℝ V) (d x : ℝ) (v : V) : V := d • v + x • R v

private theorem factor (R : Module.End ℝ V) (v : V) (h : 0 < d + x) :
    operator R d x v = (d+x)⁻¹ • numerator R d x v := by
  have he : numerator R d x v = (d+x) • R v + d • (v - R v) := by
    unfold numerator
    module
  rw [he,smul_add,inv_smul_smul₀ h.ne',smul_smul,mul_comm,← div_eq_mul_inv]
  rfl

private theorem scalar (R : Module.End ℝ V) (v : V) (a d x : ℝ) :
    numerator R d x (a • v) = a • numerator R d x v := by
  simp only [numerator,map_smul]
  module

/-- Normalized operators for disjoint adjacent transpositions commute. -/
theorem disjoint (h : ∀ v, R (S v) = S (R v))
    (hd : 0 < d) (hx : 0 ≤ x) (hy : 0 ≤ y) (v : V) :
    operator R d x (operator S d y v) = operator S d y (operator R d x v) := by
  simp only [factor R _ (add_pos_of_pos_of_nonneg hd hx),
    factor S _ (add_pos_of_pos_of_nonneg hd hy), scalar]
  rw [smul_comm]
  congr 1
  congr 1
  simp only [numerator,map_add,map_smul,h]
  module

/-- The three consecutive differences are $x$, $x+y$, and $y$. -/
theorem braid (hR : Function.Involutive R) (hS : Function.Involutive S)
    (h : ∀ v, R (S (R v)) = S (R (S v)))
    (hd : 0 < d) (hx : 0 ≤ x) (hy : 0 ≤ y) (v : V) :
    operator R d x (operator S d (x+y) (operator R d y v)) =
    operator S d y (operator R d (x+y) (operator S d x v)) := by
  have hx' := add_pos_of_pos_of_nonneg hd hx
  have hy' := add_pos_of_pos_of_nonneg hd hy
  have hxy := add_pos_of_pos_of_nonneg hd (add_nonneg hx hy)
  simp only [factor R _ hx',factor S _ hx',factor R _ hy',factor S _ hy',
    factor R _ hxy,factor S _ hxy,scalar,smul_smul]
  have hb : numerator R d x (numerator S d (x+y) (numerator R d y v)) =
      numerator S d y (numerator R d (x+y) (numerator S d x v)) := by
    simp only [numerator,map_add,map_smul,hR v,hS v,h v]
    module
  rw [hb]
  congr 1
  ring

end ExchangeRelations
end ClassicalFPP.SectionNine
