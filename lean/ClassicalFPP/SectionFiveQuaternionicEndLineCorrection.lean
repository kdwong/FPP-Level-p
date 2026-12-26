import ClassicalFPP.SectionFiveQuaternionicEndFrobeniusTypes
import ClassicalFPP.SectionFiveQuaternionicOrdinaryFactorDifferential

/-! The end correction on the two-dimensional defining representation. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.ClassicalAndExceptionalGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 500000

namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing

private theorem hEndLineDegreeZero (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
    (z : Sym[ℂ]^0 (ℂ × ℂ)) : quaternionicCompactLineSymmetricLieAction 0 X z = 0 := by
  have he : quaternionicCompactLineSymmetricLieAction 0 X = 0 := by
    apply LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ℂ (Fin 0) (ℂ × ℂ))
    intro v
    rw [quaternionicCompactLineSymmetricLieAction_derivation, symmetricPowerDerivation_tprod]
    simp
  rw [he, LinearMap.zero_apply]

/-- On the paired line the correction is $3/2$ for a trivial target and zero for a trivial source of positive target degree. -/
theorem quaternionicEndPairedLineCorrection (k r : ℕ)
    (φ : ((ℂ × ℂ) ⊗[ℂ] Sym[ℂ]^r (ℂ × ℂ)) →ₗ[ℂ] Sym[ℂ]^k (ℂ × ℂ))
    (hsmall : k = 0 ∨ r = 0)
    (hφ : ∀ (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) v,
      φ (TensorProduct.map (quaternionicCompactLineDefiningLieAction X) LinearMap.id v +
        TensorProduct.map LinearMap.id (quaternionicCompactLineSymmetricLieAction r X) v) =
          quaternionicCompactLineSymmetricLieAction k X (φ v))
    (z : Sym[ℂ]^r (ℂ × ℂ)) :
    -((1 / 2 : ℂ) • φ (((0, 1) : ℂ × ℂ) ⊗ₜ[ℂ]
      quaternionicCompactLineSymmetricLieAction r (TauCeti.slFinTwoBasis ℂ 0) z)) -
      (1 / 2 : ℂ) • φ (((1, 0) : ℂ × ℂ) ⊗ₜ[ℂ]
        quaternionicCompactLineSymmetricLieAction r (TauCeti.slFinTwoBasis ℂ 2) z) =
      (if k = 0 then (3 / 2 : ℂ) else 0) • φ (((1, 0) : ℂ × ℂ) ⊗ₜ[ℂ] z) := by
  by_cases hk : k = 0
  · subst k
    let u : ℂ × ℂ := (1, 0)
    let v : ℂ × ℂ := (0, 1)
    let E := TauCeti.slFinTwoBasis ℂ 0
    let H := TauCeti.slFinTwoBasis ℂ 2
    have hE : quaternionicCompactLineDefiningLieAction E v = (2 : ℂ) • u := by
      rw [quaternionicCompactLineDefiningLieAction_raising]
      ext <;> norm_num [u, v]
    have hH : quaternionicCompactLineDefiningLieAction H u = u := by
      rw [quaternionicCompactLineDefiningLieAction_cartan]
      simp [u]
    have he := hφ E (v ⊗ₜ[ℂ] z)
    have hh := hφ H (u ⊗ₜ[ℂ] z)
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, hE, ← TensorProduct.smul_tmul',
      map_add, map_smul, hEndLineDegreeZero] at he
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, hH,
      map_add, hEndLineDegreeZero] at hh
    have he' : φ (v ⊗ₜ[ℂ] quaternionicCompactLineSymmetricLieAction r E z) =
        -((2 : ℂ) • φ (u ⊗ₜ[ℂ] z)) := by
      rw [eq_neg_iff_add_eq_zero, add_comm]
      exact he
    have hh' : φ (u ⊗ₜ[ℂ] quaternionicCompactLineSymmetricLieAction r H z) =
        -φ (u ⊗ₜ[ℂ] z) := by
      rw [eq_neg_iff_add_eq_zero, add_comm]
      exact hh
    change -((1 / 2 : ℂ) • φ (v ⊗ₜ[ℂ] quaternionicCompactLineSymmetricLieAction r E z)) -
      (1 / 2 : ℂ) • φ (u ⊗ₜ[ℂ] quaternionicCompactLineSymmetricLieAction r H z) = _
    rw [he', hh', if_pos (rfl : (0 : ℕ) = 0)]
    simp only [smul_neg, neg_neg, sub_neg_eq_add, smul_smul, ← add_smul]
    congr 1
    norm_num
  · have hr := hsmall.resolve_left hk
    subst r
    simp [hk, hEndLineDegreeZero]

theorem quaternionicEndDefiningLowering :
    quaternionicCompactLineDefiningLieAction (TauCeti.slFinTwoBasis ℂ 1)
      ((1, 0) : ℂ × ℂ) = (1 / 2 : ℂ) • ((0, 1) : ℂ × ℂ) := by
  letI := quaternionicCompactLineDefining
  change TauCeti.Comodule.coactComponent
    (tangentFunctional (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra 1)
      (quaternionicCompactLineTangentHom (TauCeti.slFinTwoBasis ℂ 1))) (1, 0) = _
  rw [quaternionicCompactLineDefining_differential]
  change symplecticLinePairAction
    ((quaternionicCompactDefiningLieEquiv 1)
      ((quaternionicCompactDefiningLieEquiv 1).symm
        (minusculeLineLieHom 0 (TauCeti.slFinTwoBasis ℂ 1)))).val (1, 0) = _
  rw [LieEquiv.apply_symm_apply, minusculeLineLieHom_basis]
  norm_num [minusculeNegativeLongRoot, symplecticLinePairAction, Matrix.fromBlocks]

end ClassicalFPP.SectionFive
