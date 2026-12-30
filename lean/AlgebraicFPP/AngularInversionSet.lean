import AlgebraicFPP.AngularNilradical
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith

/-! Ordering the crossings required for a prescribed second chamber. -/


noncomputable section
open Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct

namespace ClassicalFPP.OrdinaryInduction.Angular
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  (C : PositiveCartan g)


open Filter

private theorem eventually_different {a b c d : ℝ} (hab : a ≠ b) :
    ∀ᶠ t : ℝ in atTop, a + t*c ≠ b + t*d := by
  by_cases h : c = d
  · exact Eventually.of_forall (fun t ↦ by simpa [h] using hab)
  filter_upwards [eventually_gt_atTop ((b-a)/(c-d))] with t ht
  intro he
  apply (ne_of_gt ht)
  exact (eq_div_iff (sub_ne_zero.mpr h)).mpr (by linarith)

private theorem eventually_crossings_injective (U V : C.h)
    (hv : Function.Injective (fun i ↦ crossing C i V)) :
    ∀ᶠ t : ℝ in atTop, Function.Injective (fun i ↦ crossing C i (V + t • U)) := by
  have hd : ∀ᶠ t : ℝ in atTop, ∀ i j : Pos C, i ≠ j →
      crossing C i (V + t • U) ≠ crossing C j (V + t • U) := by
    refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
    by_cases hij : i = j
    · exact Eventually.of_forall (fun _ hn ↦ False.elim (hn hij))
    have he := eventually_different (c := crossing C i U) (d := crossing C j U)
      (show crossing C i V ≠ crossing C j V from fun h ↦ hij (hv h))
    filter_upwards [he] with t ht
    intro _
    simpa only [map_add, map_smul, smul_eq_mul] using ht
  filter_upwards [hd] with t ht
  intro i j he
  by_contra h
  exact ht i j h he

private theorem eventually_crossing_sign (S : Finset (Pos C)) (U V : C.h)
    (i : Pos C) (hu : 0 < (signed C S i U).re) :
    ∀ᶠ t : ℝ in atTop, i ∈ S ↔ crossing C i (V + t • U) < 0 := by
  have hn : crossing C i U < 0 ∨ 0 < crossing C i U := by
    rw [crossing_apply, div_lt_iff₀ (root_pos C i), zero_mul,
      lt_div_iff₀ (root_pos C i), zero_mul]
    unfold signed at hu
    split at hu
    · exact Or.inl (by simpa only [LinearMap.neg_apply, Complex.neg_re, neg_pos] using hu)
    · exact Or.inr hu
  filter_upwards [eventually_gt_atTop (-crossing C i V / crossing C i U)] with t ht
  rw [map_add, map_smul, smul_eq_mul]
  rcases hn with h | h
  · have hi : i ∈ S := by
      by_contra he
      rw [signed, if_neg he] at hu
      rw [crossing_apply, div_lt_iff₀ (root_pos C i), zero_mul] at h
      exact (not_lt.mpr hu.le) h
    exact iff_of_true hi (by linarith [(div_lt_iff_of_neg h).mp ht])
  · have hi : i ∉ S := by
      intro he
      rw [signed, if_pos he, LinearMap.neg_apply, Complex.neg_re, neg_pos] at hu
      rw [crossing_apply, lt_div_iff₀ (root_pos C i), zero_mul] at h
      exact (not_lt.mpr h.le) hu
    exact iff_of_false hi (by linarith [(div_lt_iff₀ h).mp ht])

/-- The prescribed inversion set is an initial segment of a simple
crossing order. The order need not be fixed in advance. -/
theorem exists_initial_crossings (S : Finset (Pos C)) (U : C.h)
    (hu : ∀ i, 0 < (signed C S i U).re) :
    ∃ T : C.h, Function.Injective (fun i ↦ crossing C i T) ∧
      ∀ i ∈ S, ∀ j, crossing C j T < crossing C i T → j ∈ S := by
  obtain ⟨V,hv⟩ := exists_simple_crossings C
  have hn : ∀ᶠ t : ℝ in atTop, ∀ i, i ∈ S ↔ crossing C i (V + t • U) < 0 :=
    eventually_all.mpr (fun i ↦ eventually_crossing_sign C S U V i (hu i))
  obtain ⟨t,hi,ht⟩ := ((eventually_crossings_injective C U V hv).and hn).exists
  exact ⟨V + t • U, hi, fun i h j e ↦ (ht j).mpr (e.trans ((ht i).mp h))⟩

end ClassicalFPP.OrdinaryInduction.Angular
