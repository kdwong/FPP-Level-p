import ClassicalFPP.SectionFiveQuaternionicLineCoordinates

/-! The exact determinant-degree compensation in the quaternionic inducing coefficient. -/

noncomputable section
open Langlands.RealCoveringGroups
open scoped Quaternion
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 300000

namespace ClassicalFPP.SectionFive

/-- The unnormalized defining quaternionic action in the prescribed
two-dimensional complex coordinates. -/
def quaternionicLineComplexLeft : Representation ℂ ℍˣ (ℂ × ℂ) :=
  quaternionComplexCoordinates.conjRingEquiv.toMonoidHom.comp quaternionicLineLeft

theorem quaternionicLineComplexNormalized_eq (q : ℍˣ) :
    quaternionicLineComplexNormalized q =
      ((‖(q : ℍ)‖⁻¹ : ℝ) : ℂ) • quaternionicLineComplexLeft q := by
  apply LinearMap.ext
  intro v
  change quaternionComplexCoordinates
    (quaternionicLineNormalizedLeft q (quaternionComplexCoordinates.symm v)) = _
  rw [quaternionicLineNormalizedLeft_apply, map_smul]
  rfl

/-- Subtracting half the symmetric degree from the reduced-norm exponent
exactly compensates for the scalar degree of the raw defining action. -/
theorem quaternionicReducedNormPower_degree_compensation (k : ℕ) (x : ℝ) (q : ℍˣ) :
    quaternionicReducedNormPower (x - (k : ℝ) / 2) q =
      quaternionicReducedNormPower x q * (((‖(q : ℍ)‖⁻¹ : ℝ) : ℂ) ^ k) := by
  have hn : 0 < ‖(q : ℍ)‖ := norm_pos_iff.mpr (Units.ne_zero q)
  have hp : (‖(q : ℍ)‖ ^ 2 : ℝ) ^ ((k : ℝ) / 2) = ‖(q : ℍ)‖ ^ k := by
    rw [← Real.rpow_natCast_mul (norm_nonneg (q : ℍ)) 2]
    norm_num only [Nat.cast_ofNat]
    rw [show (2 : ℝ) * ((k : ℝ) / 2) = (k : ℝ) by ring, Real.rpow_natCast]
  rw [quaternionicReducedNormPower_apply, quaternionicReducedNormPower_apply,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  apply congrArg (fun t : ℝ ↦ (t : ℂ))
  rw [Real.rpow_sub (sq_pos_of_pos hn), hp, div_eq_mul_inv, inv_pow]

/-- On every symmetric tensor, the literal quaternionic coefficient
$\sigma_k\operatorname{Nrd}^x$ is the raw symmetric action multiplied by
$\operatorname{Nrd}^{x-k/2}$, including degree zero. -/
theorem quaternionicLineComplexInducing_tprod_degree_compensation
    (k : ℕ) (x : ℝ) (q : ℍˣ) (v : Fin k → ℂ × ℂ) :
    quaternionicLineComplexInducing k x q (SymmetricPower.tprod ℂ v) =
      quaternionicReducedNormPower (x - (k : ℝ) / 2) q •
        SymmetricPower.tprod ℂ (fun j ↦ quaternionicLineComplexLeft q (v j)) := by
  rw [quaternionicLineComplexInducing_eq]
  change quaternionicReducedNormPower x q •
    (quaternionicLineComplexSymmetricPower k q (SymmetricPower.tprod ℂ v)) = _
  rw [show quaternionicLineComplexSymmetricPower k q (SymmetricPower.tprod ℂ v) = _ from
    (exists_symmetricPower_representation quaternionicLineComplexNormalized k).choose_spec q v]
  have he : quaternionicLineComplexNormalized q ∘ v =
      fun j ↦ ((‖(q : ℍ)‖⁻¹ : ℝ) : ℂ) • quaternionicLineComplexLeft q (v j) := by
    funext j
    exact LinearMap.congr_fun (quaternionicLineComplexNormalized_eq q) (v j)
  rw [he, (SymmetricPower.tprod ℂ).map_smul_univ]
  simp only [Finset.prod_const, Finset.card_fin, smul_smul]
  rw [quaternionicReducedNormPower_degree_compensation]

end ClassicalFPP.SectionFive
