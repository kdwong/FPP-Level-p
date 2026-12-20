import ClassicalFPP.SectionFiveQuaternionicLineCoordinates
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymmetricPowerPairing

/-! The nonzero torus weight-k vector in the actual quaternionic line coefficient. -/

noncomputable section
open Langlands.RealCoveringGroups
open scoped Quaternion TensorProduct

namespace ClassicalFPP.SectionFive

/-- The pure symmetric tensor of the first defining coordinate vector. -/
def quaternionicLineComplexHighest (k : ℕ) : Sym[ℂ]^k (ℂ × ℂ) :=
  SymmetricPower.tprod ℂ (fun _ : Fin k ↦ (1, 0))

theorem quaternionicLineComplexHighest_ne_zero (k : ℕ) :
    quaternionicLineComplexHighest k ≠ 0 := by
  let φ : Module.Dual ℂ (ℂ × ℂ) := LinearMap.fst ℂ ℂ ℂ
  obtain ⟨P, hP, _⟩ := exists_symmetricPower_dual_pairing (V := ℂ × ℂ) k
  intro hz
  have h := hP (fun _ : Fin k ↦ φ) (fun _ : Fin k ↦ (1, 0))
  rw [← quaternionicLineComplexHighest, hz, map_zero] at h
  have hφ : φ (1, 0) = 1 := rfl
  simp only [hφ, Finset.prod_const, one_pow] at h
  have hs : (∑ _ : Equiv.Perm (Fin k), (1 : ℂ)) = (k.factorial : ℂ) := by
    simp [Finset.sum_const, Fintype.card_perm]
  rw [hs, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))] at h
  exact zero_ne_one h

/-- On the diagonal compact torus, the distinguished tensor has weight
`k`, for every continuous exponent `x`, including `k=0`. -/
theorem quaternionicLineComplexHighest_torus (k : ℕ) (x : ℝ)
    (q : ℍˣ) (hq : ‖(q : ℍ)‖ = 1)
    (hdiagonal : (quaternionComplexCoordinates (q : ℍ)).2 = 0) :
    quaternionicLineComplexInducing k x q (quaternionicLineComplexHighest k) =
      (quaternionComplexCoordinates (q : ℍ)).1 ^ k • quaternionicLineComplexHighest k := by
  have hn : ‖(q : ℍ)‖₊ = 1 := by ext; exact hq
  have hχ : quaternionicReducedNormPower x q = 1 := by
    simp only [quaternionicReducedNormPower, quaternionicReducedNormNN, MonoidHom.coe_mk,
      OneHom.coe_mk, hn, one_pow, NNReal.one_rpow, NNReal.coe_one, Complex.ofReal_one]
  rw [quaternionicLineComplexInducing_eq, hχ, one_smul]
  have hσ : quaternionicLineComplexSymmetricPower k q
      (SymmetricPower.tprod ℂ (fun _ : Fin k ↦ ((1, 0) : ℂ × ℂ))) =
      SymmetricPower.tprod ℂ
        (fun _ : Fin k ↦ quaternionicLineComplexNormalized q (1, 0)) :=
    (exists_symmetricPower_representation quaternionicLineComplexNormalized k).choose_spec q _
  change quaternionicLineComplexSymmetricPower k q
    (SymmetricPower.tprod ℂ (fun _ : Fin k ↦ ((1, 0) : ℂ × ℂ))) = _
  rw [hσ]
  have he : quaternionicLineComplexNormalized q (1, 0) =
      (quaternionComplexCoordinates (q : ℍ)).1 • ((1, 0) : ℂ × ℂ) := by
    rw [quaternionicLineComplexNormalized_apply_of_norm_one q hq]
    simp [hdiagonal]
  simp_rw [he]
  simpa only [quaternionicLineComplexHighest, Finset.prod_const, Finset.card_fin] using
    (SymmetricPower.tprod ℂ (ι := Fin k) (M := ℂ × ℂ)).map_smul_univ
      (fun _ ↦ (quaternionComplexCoordinates (q : ℍ)).1) (fun _ ↦ (1, 0))

end ClassicalFPP.SectionFive
