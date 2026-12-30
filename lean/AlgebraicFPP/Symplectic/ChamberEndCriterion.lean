import AlgebraicFPP.Symplectic.ChamberEndDifferences

/-! Incompatibility between a nonzero paired-line coefficient and vanishing
of its contraction at a nonsingular end wall. -/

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


theorem end_contraction_impossible {V : Type} [AddCommGroup V] [Module ℂ V]
    {m : ℕ} (r k : ℕ) (x : ℂ)
    (A : (ℂ ⊗[ℝ] quaternionicSymplecticRealLie
      (signaturePlaneSign (Fin (1 + m)) (Fin 1))) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (Ev : V →ₗ[ℂ] Sym[ℂ]^k (ℂ × ℂ)) (b : Sym[ℂ]^r (ℂ × ℂ) → (endPositiveDefining m) →ₗ[ℂ] V)
    (φ : ((ℂ × ℂ) ⊗[ℂ] Sym[ℂ]^r (ℂ × ℂ)) →ₗ[ℂ] Sym[ℂ]^k (ℂ × ℂ))
    (hφ : φ ≠ 0) (hsmall : k = 0 ∨ r = 0)
    (hline : ∀ (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) z,
      φ (TensorProduct.map (quaternionicCompactLineDefiningLieAction X) LinearMap.id z +
        TensorProduct.map LinearMap.id (quaternionicCompactLineSymmetricLieAction r X) z) =
        quaternionicCompactLineSymmetricLieAction k X (φ z))
    (hratio : let κ : ℝ := if k = 0 then (m : ℝ) + 3 / 2 else (m : ℝ)
              ((κ : ℂ) - x) / ((κ : ℂ) + x) ≠ 0)
    (hEvalE : ∀ y, Ev (b y ((endPositiveE m) 0)) = φ (((1, 0) : ℂ × ℂ) ⊗ₜ[ℂ] y))
    (hEvalF : ∀ y, Ev (b y ((endPositiveF m) 0)) = φ (((0, 1) : ℂ × ℂ) ⊗ₜ[ℂ] y))
    (hSpectral : ∀ (t₀ : ℝ), 0 < t₀ → ∀ Y,
      ⁅(endSplit m), ⁅(endSplit m), Y⁆⁆ = (t₀ : ℂ) ^ 2 • Y → ∀ w,
      (t₀ : ℂ) • Ev (A Y w) + Ev (A ⁅(endSplit m), Y⁆ w) = 0)
    (hCompact : ∀ z (X : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
      (Y : LieAlgebra.Symplectic.sp (Fin 1) ℂ) (w : (endPositiveDefining m)),
      A ((endCompactProductInclusion m) (X, Y)) (b z w) =
        b z (minusculeDefiningLieHom X w) +
        b (quaternionicCompactMatrixAction 1 (quaternionicCompactLineSymmetric r)
          (exchangeSignLieEquiv (Fin 1) Y) z) w)
    (hbzero : ∀ w, b 0 w = 0)
    (hSplit : ∀ z, Ev (A (endSplit m) (b z ((endPositiveE m) 0))) =
      (2 * x + 2 * (m : ℂ) + 3) • φ (((1, 0) : ℂ × ℂ) ⊗ₜ[ℂ] z))
    (hsum : ∀ z,
      let YE (j : Fin (1 + m)) := (endNoncompactSlice m) endNegativeE ((endPositiveE m) j)
      let YF (j : Fin (1 + m)) := (endNoncompactSlice m) endNegativeE ((endPositiveF m) j)
      let fE (j : Fin (1 + m)) := b z ((endPositiveE m) j)
      let fF (j : Fin (1 + m)) := b z ((endPositiveF m) j)
      let term (j : Fin (1 + m)) := Ev (A (YE j) (fF j)) - Ev (A (YF j) (fE j))
      ∑ j, term j = 0) : False := by
  let endWeight : ℂ := 2 * x + 2 * (m : ℂ) + 3
  let u : ℂ × ℂ := (1, 0)
  let v : ℂ × ℂ := (0, 1)
  obtain ⟨z,hz⟩ := lineIntertwiner_nonzero_on_first_vector r k φ hφ hline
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
  have hdiff := hEndDifferences r z A Ev b φ endWeight hEvalE hEvalF
    hSpectral (hCompact z) hbzero (hSplit z)
  have hCorrection := quaternionicEndPairedLineCorrection k r φ hsmall hline z
  change -((1 / 2 : ℂ) • q) - (1 / 2 : ℂ) • d =
    (if k = 0 then (3 / 2 : ℂ) else 0) • p at hCorrection
  let κ : ℝ := if k = 0 then (m : ℝ) + 3 / 2 else (m : ℝ)
  have hscalar : ((κ : ℂ) - x) • p = 0 :=
    quaternionicEnd_scalar_smul_eq_zero k x p q d term hdiff.1 hdiff.2 (hsum z) hCorrection
  have hnonzero : (κ : ℂ) - x ≠ 0 := by
    intro hzero
    change ((κ : ℂ) - x) / ((κ : ℂ) + x) ≠ 0 at hratio
    exact hratio (by rw [hzero, zero_div])
  exact hz ((smul_eq_zero.mp hscalar).resolve_left hnonzero)

end ClassicalFPP.SectionFive.Chamber
