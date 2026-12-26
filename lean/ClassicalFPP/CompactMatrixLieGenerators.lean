import ClassicalFPP.CompactMatrixConjugation
import Mathlib.Algebra.Lie.UniversalEnveloping

noncomputable section

open Matrix
open scoped Matrix.Norms.Elementwise

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n g : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  [LieRing g] [LieAlgebra ℂ g]

local notation "M" => Matrix n n ℂ
local notation "G" => Matrix.GeneralLinearGroup n ℂ
local notation "U" => UniversalEnvelopingAlgebra ℂ g

def matrixConjugation (p : G) : M →ₐ[ℂ] M where
  toFun a := (p : M) * a * (↑p⁻¹ : M)
  map_one' := by rw [mul_one, Units.mul_inv]
  map_mul' a b := by
    calc
      (p : M) * (a * b) * (↑p⁻¹ : M) =
          (p : M) * a * ((↑p⁻¹ : M) * (p : M)) * b * (↑p⁻¹ : M) := by
        rw [Units.inv_mul, mul_one, mul_assoc (p : M) a b]
      _ = ((p : M) * a * (↑p⁻¹ : M)) * ((p : M) * b * (↑p⁻¹ : M)) := by
        noncomm_ring
  map_zero' := by rw [mul_zero, zero_mul]
  map_add' a b := by simp only [mul_add, add_mul]
  commutes' z := by
    rw [← Algebra.commutes z (p : M), mul_assoc, Units.mul_inv, mul_one]

private theorem matrixConjugation_apply (p : G) (a : M) :
    matrixConjugation p a = (p : M) * a * (↑p⁻¹ : M) := rfl

/-- If the matrices of a Lie algebra generate the full matrix algebra,
uniform boundedness of the conjugates of the Lie algebra elements implies
uniform boundedness of the conjugates of every matrix unit. -/
theorem bounded_matrixUnits_of_bounded_lieGenerators
    (r : g →ₗ⁅ℂ⁆ M) (hr : Function.Surjective (UniversalEnvelopingAlgebra.lift ℂ r))
    (L : Subgroup G)
    (hL : ∀ x : g, ∃ c : ℝ, ∀ p ∈ L, ‖matrixConjugation p (r x)‖ ≤ c) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ p ∈ L, ∀ i j,
      ‖(p : M) * Matrix.single i j 1 * (↑p⁻¹ : M)‖ ≤ c := by
  let S : Subalgebra ℂ M :=
    { carrier := {a | ∃ K : Set M, IsCompact K ∧ ∀ p ∈ L, matrixConjugation p a ∈ K}
      zero_mem' := ⟨{0}, isCompact_singleton, by simp⟩
      one_mem' := ⟨{1}, isCompact_singleton, by simp⟩
      add_mem' := by
        rintro a b ⟨A, hA, ha⟩ ⟨B, hB, hb⟩
        refine ⟨(fun u : M × M ↦ u.1 + u.2) '' (A ×ˢ B),
          (hA.prod hB).image (continuous_fst.add continuous_snd), ?_⟩
        intro p hp
        exact ⟨(matrixConjugation p a, matrixConjugation p b),
          ⟨ha p hp, hb p hp⟩, (map_add (matrixConjugation p) a b).symm⟩
      mul_mem' := by
        rintro a b ⟨A, hA, ha⟩ ⟨B, hB, hb⟩
        refine ⟨(fun u : M × M ↦ u.1 * u.2) '' (A ×ˢ B),
          (hA.prod hB).image (continuous_fst.mul continuous_snd), ?_⟩
        intro p hp
        exact ⟨(matrixConjugation p a, matrixConjugation p b),
          ⟨ha p hp, hb p hp⟩, (map_mul (matrixConjugation p) a b).symm⟩
      algebraMap_mem' := by
        intro z
        exact ⟨{algebraMap ℂ M z}, isCompact_singleton, by simp⟩ }
  have hS (x : g) : r x ∈ S := by
    obtain ⟨c, hc⟩ := hL x
    exact ⟨Metric.closedBall 0 c, isCompact_closedBall _ _, by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hc⟩
  let rS : g →ₗ⁅ℂ⁆ S :=
    { toLinearMap := r.toLinearMap.codRestrict S.toSubmodule hS
      map_lie' := by
        intro x y
        exact Subtype.ext (r.map_lie x y) }
  let e : U →ₐ[ℂ] S := UniversalEnvelopingAlgebra.lift ℂ rS
  have he : S.val.comp e = UniversalEnvelopingAlgebra.lift ℂ r := by
    apply (UniversalEnvelopingAlgebra.lift_unique (R := ℂ) (f := r) _).mp
    funext x
    change (↑(e (UniversalEnvelopingAlgebra.ι ℂ x)) : M) = r x
    exact congrArg (fun y : S ↦ y.val) (UniversalEnvelopingAlgebra.lift_ι_apply ℂ rS x)
  have hunit (i j : n) : ∃ c : ℝ, ∀ p ∈ L,
      ‖matrixConjugation p (Matrix.single i j 1)‖ ≤ c := by
    obtain ⟨x, hx⟩ := hr (Matrix.single i j 1)
    have hm : Matrix.single i j 1 ∈ S := by
      rw [← hx, ← he]
      exact (e x).property
    obtain ⟨K, hK, hk⟩ := hm
    obtain ⟨c, hc⟩ := (Metric.isBounded_iff_subset_closedBall (0 : M)).mp hK.isBounded
    refine ⟨c, fun p hp ↦ ?_⟩
    have h := hc (hk p hp)
    simpa only [Metric.mem_closedBall, dist_zero_right] using h
  choose c hc using hunit
  obtain ⟨b, hb⟩ := Finite.bddAbove_range (fun ij : n × n ↦ c ij.1 ij.2)
  exact ⟨max 0 b, le_max_left _ _, fun p hp i j ↦
    (hc i j p hp).trans ((hb ⟨(i, j), rfl⟩).trans (le_max_right _ _))⟩

/-- An invariant positive form for a matrix action follows once its
determinant has unit modulus and its conjugation on the generating Lie
algebra has bounded orbits. -/
theorem matrixSubgroup_exists_positive_form_of_bounded_lieGenerators
    (r : g →ₗ⁅ℂ⁆ M) (hr : Function.Surjective (UniversalEnvelopingAlgebra.lift ℂ r))
    (L : Subgroup G) (hdet : ∀ p ∈ L, ‖(p : M).det‖ = 1)
    (hL : ∀ x : g, ∃ c : ℝ, ∀ p ∈ L, ‖(p : M) * r x * (↑p⁻¹ : M)‖ ≤ c) :
    ∃ b : (n → ℂ) →ₗ⋆[ℂ] (n → ℂ) →ₗ[ℂ] ℂ,
      b.IsSymm ∧ (∀ p ∈ L, ∀ v w, b ((p : M) *ᵥ v) ((p : M) *ᵥ w) = b v w) ∧
      ∀ v, v ≠ 0 → 0 < (b v v).re := by
  obtain ⟨c, hc, hunit⟩ := bounded_matrixUnits_of_bounded_lieGenerators r hr L hL
  exact matrixSubgroup_exists_positive_form_of_bounded_conjugation L c hc hdet hunit

end ClassicalFPP
