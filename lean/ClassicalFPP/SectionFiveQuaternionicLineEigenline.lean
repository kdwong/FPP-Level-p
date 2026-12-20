import ClassicalFPP.SectionFiveQuaternionicLineCyclic
import ClassicalFPP.SymmetricPowerEigenline
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.LinearAlgebra.Basis.Fin

/-! The extremal torus eigenspace of the actual quaternionic symmetric-power coefficient. -/

noncomputable section
open Langlands.RealCoveringGroups
open scoped Quaternion TensorProduct

namespace ClassicalFPP.SectionFive

private theorem primitive_torus_tensor_unique (k : ℕ) (z : ℂ)
    (hz : IsPrimitiveRoot z (2 * (k + 1))) (f : Fin k → Fin 2)
    (hf : (∏ i, if f i = 0 then z else z⁻¹) = z ^ k) : f = fun _ ↦ 0 := by
  classical
  have hz0 : z ≠ 0 := (hz.isUnit (by omega)).ne_zero
  let S := Finset.univ.filter (fun i : Fin k ↦ f i = 0)
  have hcard : S.card ≤ k := by
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_fin k)
  have he : z ^ k * (∏ i, if f i = 0 then z else z⁻¹) = z ^ (2 * S.card) := by
    calc
      _ = ∏ i : Fin k, z * (if f i = 0 then z else z⁻¹) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      _ = ∏ i : Fin k, if f i = 0 then z ^ 2 else 1 := by
        apply Finset.prod_congr rfl
        intro i _
        split_ifs <;> simp only [pow_two, mul_inv_cancel₀ hz0]
      _ = z ^ (2 * S.card) := by
        simp only [Finset.prod_ite, Finset.prod_const, one_pow, mul_one, ← pow_mul]
        rfl
  rw [hf, ← pow_add] at he
  have hc := hz.pow_inj (by omega : k + k < 2 * (k + 1))
    (by omega : 2 * S.card < 2 * (k + 1)) he
  have heq : S = Finset.univ := Finset.eq_of_subset_of_card_le
    (Finset.filter_subset _ _) (by simp only [Finset.card_fin]; omega)
  funext i
  have hi : i ∈ S := heq.symm ▸ Finset.mem_univ i
  exact (Finset.mem_filter.mp hi).2

/-- A norm-one complex number regarded as a norm-one quaternion. -/
def quaternionicUnitCircle (z : ℂ) (hz : ‖z‖ = 1) : unitary ℍ :=
  ⟨Quaternion.coeComplex z, by
    have hs : Quaternion.normSq (Quaternion.coeComplex z) = 1 := by
      rw [Quaternion.normSq_eq_norm_mul_self, endQuaternionComplex_norm, hz, one_mul]
    constructor <;> simp only [Quaternion.star_mul_self, Quaternion.self_mul_star, hs,
      Quaternion.coe_one]⟩

private theorem quaternionicUnitCircle_basis (z : ℂ) (hz : ‖z‖ = 1) (j : Fin 2) :
    quaternionicLineComplexNormalized (Unitary.toUnits (quaternionicUnitCircle z hz))
      (Module.Basis.finTwoProd ℂ j) =
      (if j = 0 then z else z⁻¹) • Module.Basis.finTwoProd ℂ j := by
  have hz0 : z ≠ 0 := by intro he; simp [he] at hz
  have hstar : star z = z⁻¹ := by
    apply mul_right_cancel₀ hz0
    rw [inv_mul_cancel₀ hz0]
    change (starRingEnd ℂ) z * z = 1
    rw [← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq, hz, one_pow]
    rfl
  have hc : quaternionComplexCoordinates
      ((Unitary.toUnits (quaternionicUnitCircle z hz) : ℍˣ) : ℍ) = (z, 0) := by
    apply Prod.ext
    · change (⟨z.re, z.im⟩ : ℂ) = z
      exact Complex.eta z
    · change (⟨0, -(0 : ℝ)⟩ : ℂ) = 0
      norm_num
      rfl
  rw [quaternionicLineComplexNormalized_apply_of_norm_one _
    (CStarRing.norm_coe_unitary (quaternionicUnitCircle z hz)), hc]
  fin_cases j <;> simp [hstar]

/-- A compact torus element whose eigenvalue on the distinguished tensor
occurs only on that tensor line. The chosen element has order `2(k+1)`. -/
theorem quaternionicUnitSymmetricPower_extremal_eigenline (k : ℕ) :
    ∃ (u : unitary ℍ) (z : ℂ),
      Module.End.eigenspace (quaternionicUnitSymmetricPower k u) (z ^ k) =
        ℂ ∙ quaternionicLineComplexHighest k := by
  let z := Complex.exp (2 * Real.pi * Complex.I / (2 * (k + 1) : ℕ))
  have hz : IsPrimitiveRoot z (2 * (k + 1)) := Complex.isPrimitiveRoot_exp _ (by omega)
  have hn : ‖z‖ = 1 := hz.norm'_eq_one (by omega)
  let u := quaternionicUnitCircle z hn
  let b := Module.Basis.finTwoProd ℂ
  let a := fun j : Fin 2 ↦ if j = 0 then z else z⁻¹
  have hT (f : Fin k → Fin 2) :
      quaternionicUnitSymmetricPower k u (SymmetricPower.tprod ℂ (b ∘ f)) =
        (∏ i, a (f i)) • SymmetricPower.tprod ℂ (b ∘ f) := by
    have hσ := (exists_symmetricPower_representation quaternionicLineComplexNormalized k).choose_spec
      (Unitary.toUnits u) (b ∘ f)
    change quaternionicLineComplexSymmetricPower k (Unitary.toUnits u)
      (SymmetricPower.tprod ℂ (b ∘ f)) = _
    rw [show quaternionicLineComplexSymmetricPower k (Unitary.toUnits u)
      (SymmetricPower.tprod ℂ (b ∘ f)) = _ from hσ]
    have he : (quaternionicLineComplexNormalized (Unitary.toUnits u) ∘ b ∘ f) =
        fun i ↦ a (f i) • b (f i) := by
      funext i
      exact quaternionicUnitCircle_basis z hn (f i)
    rw [he]
    exact (SymmetricPower.tprod ℂ).map_smul_univ _ _
  refine ⟨u, z, ?_⟩
  simpa only [a, b, if_pos rfl, Module.Basis.finTwoProd_zero, quaternionicLineComplexHighest] using
    symmetricPower_eigenspace_eq_span b k a 0 (quaternionicUnitSymmetricPower k u) hT
      (fun f hf ↦ primitive_torus_tensor_unique k z hz f (by simpa only [a, if_pos rfl] using hf))

end ClassicalFPP.SectionFive
