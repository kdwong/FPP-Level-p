import AlgebraicFPP.Symplectic.ChamberEndBracket
import AlgebraicFPP.Symplectic.ChamberJointHighest
import ClassicalFPP.SectionFiveQuaternionicEndFrobeniusTypes
import ClassicalFPP.SectionFiveQuaternionicRationalLinePrimitive
import ClassicalFPP.SectionFiveMinusculeWeights
import ClassicalFPP.SectionFiveExchangeOriginalCompact
import ClassicalFPP.SectionFiveMinusculeIndependentLines

/-! The first quaternionic line, its action, and detection on the residual invariants. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Representation UniversalEnvelopingAlgebra
open Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open scoped TensorProduct BigOperators Quaternion DirectSum Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option maxRecDepth 4000
set_option maxHeartbeats 980000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive.Chamber
attribute [local instance 100] LieRing.ofAssociativeRing

variable {m : ℕ}

abbrev endDefiningLine (m : ℕ) : (ℂ × ℂ) →ₗ[ℂ] (Fin (m + 1) ⊕ Fin (m + 1) → ℂ) :=
  (LinearMap.toSpanSingleton ℂ _ (Pi.single (.inl (0 : Fin (m + 1))) 1)).comp
      (LinearMap.fst ℂ ℂ ℂ) +
    (LinearMap.toSpanSingleton ℂ _ (Pi.single (.inr (0 : Fin (m + 1))) 1)).comp
      (LinearMap.snd ℂ ℂ ℂ)

theorem hEndDefiningLinePositive : (endDefiningLine m) ((1, 0) : ℂ × ℂ) =
    Pi.single (.inl (0 : Fin (m + 1))) 1 := by simp [endDefiningLine]

theorem hEndDefiningLineNegative : (endDefiningLine m) ((0, 1) : ℂ × ℂ) =
    Pi.single (.inr (0 : Fin (m + 1))) 1 := by simp [endDefiningLine]

theorem hEndDefiningLineAction (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) (v : ℂ × ℂ) :
    (endDefiningLine m) (quaternionicCompactLineDefiningLieAction X v) =
      minusculeDefiningLieHom (minusculeLineLieHom (0 : Fin (m + 1)) X)
        ((endDefiningLine m) v) := by
  have hsmall (Y : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :
      quaternionicCompactLineDefiningLieAction Y v =
        symplecticLinePairAction (minusculeLineLieHom (0 : Fin 1) Y).val v := by
    letI := quaternionicCompactLineDefining
    change TauCeti.Comodule.coactComponent
      (tangentFunctional (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra 1)
        (quaternionicCompactLineTangentHom Y)) v = _
    rw [quaternionicCompactLineDefining_differential]
    change symplecticLinePairAction
      ((quaternionicCompactDefiningLieEquiv 1)
        ((quaternionicCompactDefiningLieEquiv 1).symm
          (minusculeLineLieHom (0 : Fin 1) Y))).val v = _
    rw [LieEquiv.apply_symm_apply]
  have hb (k : Fin 3) :
      (endDefiningLine m) (quaternionicCompactLineDefiningLieAction (TauCeti.slFinTwoBasis ℂ k) v) =
        minusculeDefiningLieHom
          (minusculeLineLieHom (0 : Fin (m + 1)) (TauCeti.slFinTwoBasis ℂ k))
          ((endDefiningLine m) v) := by
    rw [hsmall, minusculeLineLieHom_basis, minusculeLineLieHom_basis]
    fin_cases k <;> ext (j | j)
    all_goals
      by_cases hj : j = 0 <;>
        simp [endDefiningLine, symplecticLinePairAction, minusculeDefiningLieHom,
          minusculeLongRoot, minusculeNegativeLongRoot, minusculeDiagonal,
          symplecticUpper, symmetricRoot, symplecticLevi, symplecticLeviMatrix,
          Matrix.fromBlocks, Matrix.single_apply, Matrix.diagonal_apply,
          Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Pi.single_apply, hj, eq_comm]
  rw [← (TauCeti.slFinTwoBasis ℂ).sum_repr X]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
  exact Finset.sum_congr rfl (fun k _ ↦ congrArg (fun z ↦ (TauCeti.slFinTwoBasis ℂ).repr X k • z) (hb k))

theorem hEndFirstLineDetects {V Z : Type}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]
    (φ : ((Fin (m + 1) ⊕ Fin (m + 1) → ℂ) ⊗[ℂ] V) →ₗ[ℂ] Z)
    (hφ : φ ≠ 0)
    (hresidual : ∀ (j : Fin m) w,
      φ (TensorProduct.map
        (minusculeDefiningLieHom (minusculeDiagonal (Pi.single j.succ (1 : ℂ))).val)
          LinearMap.id w) = 0) :
    φ.comp (TensorProduct.map (endDefiningLine m) LinearMap.id) ≠ 0 := by
  let U := (Fin (m + 1) ⊕ Fin (m + 1) → ℂ)
  let g := LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ
  letI : LieRingModule g U := LieRingModule.compLieHom U minusculeDefiningLieHom
  letI : LieModule ℂ g U := LieModule.compLieHom U minusculeDefiningLieHom
  intro hzero
  apply hφ
  apply TensorProduct.ext'
  intro u v
  have hpositive (j : Fin m) :
      minusculeDefiningLieHom (minusculeDiagonal (Pi.single j.succ (1 : ℂ))).val
        (Pi.single (.inl j.succ) 1) = Pi.single (.inl j.succ) 1 := by
    simpa only [minusculeSignedWeight, Sum.elim_inl, Sum.elim_inr, LinearMap.neg_apply,
      minusculeCartanCoordinate_diagonal, Pi.single_eq_same, neg_smul, one_smul] using
      minusculeDefining_weight (minusculeDiagonal (Pi.single j.succ (1 : ℂ))) (.inl j.succ)
  have hnegative (j : Fin m) :
      minusculeDefiningLieHom (minusculeDiagonal (Pi.single j.succ (1 : ℂ))).val
        (Pi.single (.inr j.succ) 1) = -Pi.single (.inr j.succ) 1 := by
    simpa only [minusculeSignedWeight, Sum.elim_inl, Sum.elim_inr, LinearMap.neg_apply,
      minusculeCartanCoordinate_diagonal, Pi.single_eq_same, neg_smul, one_smul] using
      minusculeDefining_weight (minusculeDiagonal (Pi.single j.succ (1 : ℂ))) (.inr j.succ)
  have hb (k : Fin (m + 1) ⊕ Fin (m + 1)) :
      φ ((Pi.single k 1 : U) ⊗ₜ[ℂ] v) = 0 := by
    cases k with
    | inl k =>
      cases k using Fin.cases with
      | zero =>
        have h := LinearMap.congr_fun hzero (((1, 0) : ℂ × ℂ) ⊗ₜ[ℂ] v)
        simpa only [LinearMap.comp_apply, TensorProduct.map_tmul,
          hEndDefiningLinePositive, LinearMap.id_apply, LinearMap.zero_apply] using h
      | succ j =>
        have h := hresidual j ((Pi.single (.inl j.succ) 1 : U) ⊗ₜ[ℂ] v)
        simpa only [TensorProduct.map_tmul, hpositive, LinearMap.id_apply] using h
    | inr k =>
      cases k using Fin.cases with
      | zero =>
        have h := LinearMap.congr_fun hzero (((0, 1) : ℂ × ℂ) ⊗ₜ[ℂ] v)
        simpa only [LinearMap.comp_apply, TensorProduct.map_tmul,
          hEndDefiningLineNegative, LinearMap.id_apply, LinearMap.zero_apply] using h
      | succ j =>
        have h := hresidual j ((Pi.single (.inr j.succ) 1 : U) ⊗ₜ[ℂ] v)
        have hn : -φ ((Pi.single (.inr j.succ) 1 : U) ⊗ₜ[ℂ] v) = 0 := by
          simpa only [TensorProduct.map_tmul, hnegative, LinearMap.id_apply,
            TensorProduct.neg_tmul, map_neg] using h
        exact neg_eq_zero.mp hn
  change φ (u ⊗ₜ[ℂ] v) = 0
  rw [← Finset.univ_sum_single u, TensorProduct.sum_tmul, map_sum]
  apply Finset.sum_eq_zero
  intro k _
  have hs : (Pi.single k (u k) : U) = (u k) • Pi.single k 1 := by
    simp only [← Pi.single_smul', smul_eq_mul, mul_one]
  rw [hs, ← TensorProduct.smul_tmul', map_smul, hb, smul_zero]

abbrev endPositiveLineReindex (m : ℕ) := finCongr (Nat.add_comm m 1)

abbrev endPositiveBasisReindex (m : ℕ) := Equiv.sumCongr (endPositiveLineReindex m) (endPositiveLineReindex m)

abbrev endPositiveToStandard (m : ℕ) : (endPositiveDefining m) ≃ₗ[ℂ] (Fin (m + 1) ⊕ Fin (m + 1) → ℂ) :=
  LinearEquiv.funCongrLeft ℂ ℂ (endPositiveBasisReindex m)

theorem hEndPositiveToStandardAction
    (X : LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ) (v : (endPositiveDefining m)) :
    (endPositiveToStandard m) (minusculeDefiningLieHom ((endPositiveStandardEquiv m) X) v) =
      minusculeDefiningLieHom X ((endPositiveToStandard m) v) := by
  have h := LinearMap.congr_fun
    (Matrix.mulVecLin_reindex (endPositiveBasisReindex m) (endPositiveBasisReindex m) X.val) v
  change minusculeDefiningLieHom ((endPositiveStandardEquiv m) X) v =
    (endPositiveToStandard m).symm (minusculeDefiningLieHom X ((endPositiveToStandard m) v)) at h
  exact (congrArg (endPositiveToStandard m) h).trans ((endPositiveToStandard m).apply_symm_apply _)

theorem hEndPositiveSingle (j : Fin (m + 1) ⊕ Fin (m + 1)) :
    (endPositiveToStandard m) (Pi.single ((endPositiveBasisReindex m) j) 1) = Pi.single j 1 := by
  funext i
  change (Pi.single ((endPositiveBasisReindex m) j) 1 : (endPositiveDefining m))
    ((endPositiveBasisReindex m) i) = _
  simp only [Pi.single_apply, (endPositiveBasisReindex m).injective.eq_iff]

theorem hEndPositiveFirstE :
    (endPositiveToStandard m) ((endPositiveE m) 0) = (endDefiningLine m) ((1, 0) : ℂ × ℂ) := by
  rw [hEndDefiningLinePositive]
  exact hEndPositiveSingle (.inl 0)

theorem hEndPositiveFirstF :
    (endPositiveToStandard m) ((endPositiveF m) 0) = (endDefiningLine m) ((0, 1) : ℂ × ℂ) := by
  rw [hEndDefiningLineNegative]
  exact hEndPositiveSingle (.inr 0)

theorem hEndNegativeSignRaising :
    exchangeSignLieEquiv (Fin 1) (-minusculeLongRoot 0) =
      minusculeLineLieHom (0 : Fin 1) (TauCeti.slFinTwoBasis ℂ 0) := by
  rw [minusculeLineLieHom_basis]
  apply Subtype.ext
  rw [exchangeSignLieEquiv_val]
  simp [symplecticSignMatrix, minusculeLongRoot, SectionFour.symplecticUpper,
    Matrix.fromBlocks_neg, Matrix.fromBlocks_multiply]

theorem hEndNegativeSignCartan :
    exchangeSignLieEquiv (Fin 1) (-endNegativeH) =
      -minusculeLineLieHom (0 : Fin 1) (TauCeti.slFinTwoBasis ℂ 2) := by
  rw [minusculeLineLieHom_basis]
  apply Subtype.ext
  rw [exchangeSignLieEquiv_val]
  let H := SectionFour.symplecticLeviMatrix (Matrix.diagonal (Pi.single (0 : Fin 1) (1 : ℂ)))
  change symplecticSignMatrix (Fin 1) ℂ * (-H) * symplecticSignMatrix (Fin 1) ℂ = -H
  simp only [H, symplecticSignMatrix, SectionFour.symplecticLeviMatrix,
    Matrix.fromBlocks_neg, Matrix.fromBlocks_multiply]
  simp

end ClassicalFPP.SectionFive.Chamber
