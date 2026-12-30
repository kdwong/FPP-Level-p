import AlgebraicFPP.Symplectic.ChamberEndLine
import AlgebraicFPP.Symplectic.ChamberEndSquares
import ClassicalFPP.SectionFiveQuaternionicChamberLemmas

/-! The two coefficient differences forced by the spectral equation in the end algebra. -/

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

theorem hEndDifferences {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (r : ℕ) (z : Sym[ℂ]^r (ℂ × ℂ))
    (A : (ℂ ⊗[ℝ] quaternionicSymplecticRealLie
      (signaturePlaneSign (Fin (1 + m)) (Fin 1))) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (Ev : V →ₗ[ℂ] W) (b : Sym[ℂ]^r (ℂ × ℂ) → (endPositiveDefining m) →ₗ[ℂ] V)
    (φ : ((ℂ × ℂ) ⊗[ℂ] Sym[ℂ]^r (ℂ × ℂ)) →ₗ[ℂ] W)
    (endWeight : ℂ)
    (hEvalE : ∀ y, Ev (b y ((endPositiveE m) 0)) = φ (((1, 0) : ℂ × ℂ) ⊗ₜ[ℂ] y))
    (hEvalF : ∀ y, Ev (b y ((endPositiveF m) 0)) = φ (((0, 1) : ℂ × ℂ) ⊗ₜ[ℂ] y))
    (hSpectral : ∀ (t₀ : ℝ), 0 < t₀ → ∀ Y,
      ⁅(endSplit m), ⁅(endSplit m), Y⁆⁆ = (t₀ : ℂ) ^ 2 • Y → ∀ w,
      (t₀ : ℂ) • Ev (A Y w) + Ev (A ⁅(endSplit m), Y⁆ w) = 0)
    (hCompact : ∀ (X : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
      (Y : LieAlgebra.Symplectic.sp (Fin 1) ℂ) (w : (endPositiveDefining m)),
      A ((endCompactProductInclusion m) (X, Y)) (b z w) =
        b z (minusculeDefiningLieHom X w) +
        b (quaternionicCompactMatrixAction 1 (quaternionicCompactLineSymmetric r)
          (exchangeSignLieEquiv (Fin 1) Y) z) w)
    (hbzero : ∀ w, b 0 w = 0)
    (hSplit : Ev (A (endSplit m) (b z ((endPositiveE m) 0))) =
      endWeight • φ (((1, 0) : ℂ × ℂ) ⊗ₜ[ℂ] z)) :
    let u : ℂ × ℂ := (1, 0)
    let v : ℂ × ℂ := (0, 1)
    let p := φ (u ⊗ₜ[ℂ] z)
    let q := φ (v ⊗ₜ[ℂ] quaternionicCompactLineSymmetricLieAction r
      (TauCeti.slFinTwoBasis ℂ 0) z)
    let d := φ (u ⊗ₜ[ℂ] quaternionicCompactLineSymmetricLieAction r
      (TauCeti.slFinTwoBasis ℂ 2) z)
    let YE (j : Fin (1 + m)) := (endNoncompactSlice m) endNegativeE ((endPositiveE m) j)
    let YF (j : Fin (1 + m)) := (endNoncompactSlice m) endNegativeE ((endPositiveF m) j)
    let fE (j : Fin (1 + m)) := b z ((endPositiveE m) j)
    let fF (j : Fin (1 + m)) := b z ((endPositiveF m) j)
    let term (j : Fin (1 + m)) := Ev (A (YE j) (fF j)) - Ev (A (YF j) (fE j))
    (∀ j, j ≠ 0 → term j = (2 : ℂ) • p) ∧
    term 0 = ((3 - endWeight) / 2) • p - (1 / 2 : ℂ) • q - (1 / 2 : ℂ) • d := by
  intro u v p q d YE YF fE fF term
  have hResidual (j : Fin (1 + m)) (hj : j ≠ 0) : term j = (2 : ℂ) • p := by
    have he := hSpectral 1 (by norm_num) (YE j)
      (by simpa only [Complex.ofReal_one, one_pow, one_smul] using hEndSplitSquareEResidual j hj)
      (fF j)
    have hf := hSpectral 1 (by norm_num) (YF j)
      (by simpa only [Complex.ofReal_one, one_pow, one_smul] using hEndSplitSquareFResidual j hj)
      (fE j)
    change (1 : ℂ) • Ev (A (YE j) (fF j)) + Ev (A ⁅(endSplit m), YE j⁆ (fF j)) = 0 at he
    change (1 : ℂ) • Ev (A (YF j) (fE j)) + Ev (A ⁅(endSplit m), YF j⁆ (fE j)) = 0 at hf
    have hE := hEndSplitBracketE j
    have hF := hEndSplitBracketF j
    change ⁅(endSplit m), YE j⁆ = _ at hE
    change ⁅(endSplit m), YF j⁆ = _ at hF
    dsimp only [fE, fF] at he hf
    rw [hE, if_neg hj, hCompact, hEndUpperFk, if_neg hj] at he
    rw [hF, if_neg hj, hCompact, hEndDiagonalEk] at hf
    simp only [one_smul, map_zero, LinearMap.zero_apply, hbzero, add_zero, hEvalE] at he hf
    have hneg : Ev (b z (-(endPositiveE m) 0)) = -p :=
      (map_neg (Ev.comp (b z)) ((endPositiveE m) 0)).trans (congrArg Neg.neg (hEvalE z))
    rw [hneg] at he
    change Ev (A (YF j) (fE j)) + p = 0 at hf
    exact quaternionicEnd_residual_difference p _ _ he hf
  have hFirst : term 0 = ((3 - endWeight) / 2) • p - (1 / 2 : ℂ) • q - (1 / 2 : ℂ) • d := by
    have he := hSpectral 2 (by norm_num) (YE 0)
      (by simpa only [Complex.ofReal_ofNat] using hEndSplitSquareEFirst (m := m)) (fF 0)
    have hf := hSpectral 2 (by norm_num) (endFirstFTraceFree m)
      (by simpa only [Complex.ofReal_ofNat] using hEndSplitSquareFFirst (m := m)) (fE 0)
    have hE := hEndSplitBracketE (0 : Fin (1 + m))
    change ⁅(endSplit m), YE 0⁆ = _ at hE
    dsimp only [fE, fF] at he hf
    rw [hE, if_pos rfl, hCompact, hEndUpperFk, if_pos rfl, hEndNegativeSignRaising] at he
    rw [hEndFirstFTraceFreeBracket, hCompact, hEndDiagonalEk, hEndNegativeSignCartan,
      map_neg, LinearMap.neg_apply] at hf
    change (2 : ℂ) • Ev (A (YE 0) (fF 0)) +
      Ev (b z (-((endPositiveE m) 0 + (endPositiveE m) 0)) +
        b (quaternionicCompactLineSymmetricLieAction r (TauCeti.slFinTwoBasis ℂ 0) z)
          ((endPositiveF m) 0)) = 0 at he
    have hTrace : Ev (A (endFirstFTraceFree m) (fE 0)) =
        Ev (A (YF 0) (fE 0)) - (1 / 2 : ℂ) • (endWeight • p) := by
      change Ev (A (YF 0 - (1 / 2 : ℂ) • (endSplit m)) (fE 0)) = _
      rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, hSplit]
    change (2 : ℂ) • Ev (A (endFirstFTraceFree m) (fE 0)) +
      Ev (b z ((endPositiveE m) 0) +
        b (-quaternionicCompactLineSymmetricLieAction r (TauCeti.slFinTwoBasis ℂ 2) z)
          ((endPositiveE m) 0)) = 0 at hf
    rw [hTrace] at hf
    have hneg (y : Sym[ℂ]^r (ℂ × ℂ)) : Ev (b (-y) ((endPositiveE m) 0)) =
        -φ (u ⊗ₜ[ℂ] y) := by
      rw [hEvalE, TensorProduct.tmul_neg, map_neg] <;> rfl
    simp only [map_add, map_neg, hEvalE, hEvalF] at he
    simp only [map_add, hneg, hEvalE] at hf
    change (2 : ℂ) • Ev (A (YE 0) (fF 0)) + (-(p + p) + q) = 0 at he
    change (2 : ℂ) • (Ev (A (YF 0) (fE 0)) - (1 / 2 : ℂ) • (endWeight • p)) +
      (p + -d) = 0 at hf
    exact quaternionicEnd_first_difference endWeight p q d _ _ he hf
  exact ⟨hResidual, hFirst⟩

end ClassicalFPP.SectionFive.Chamber
