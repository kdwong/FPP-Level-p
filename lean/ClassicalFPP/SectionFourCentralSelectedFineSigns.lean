import ClassicalFPP.SectionFourCentralFineResidualSigns
import ClassicalFPP.SectionFourCentralSelectedCompactProduct
import ClassicalFPP.SectionFourCentralNoLinePoints

/-! Residual signs of the prescribed fine representation in every residual rank. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour
attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable {n s j b : ℕ} (mu : Fin n → ℤ) (hmu : Antitone mu)
  (hs : 2 * s ≤ n) (hlen : 2 * s + j + b = n)
  (hform : ∀ i, mu i =
    if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
  (hc : signedContent mu ≠ 0)
  (C : BottomLayerCartan (originalNativeCompactWeightData n)
    (originalContentParabolic n mu hmu hc))
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs mu
local notation "L" => centralOriginalCommonLeviComplexRestriction s hs mu
local notation "rho" => centralOriginalCommonOrdinaryComplexRestriction s hs mu

include hlen hform

/-- The prescribed finite compact Levi type and its lowest-weight shift
determine one subset of j actual line factors on the same occurring fine
representation. The assertion includes zero residual rank. -/
theorem centralSelectedFine_residual_signs
    (theta : LeviCompactType (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n (signedContent mu)))
    (xi : C.Weight) (htheta : C.IsLeviHighestWeight theta xi)
    (hshift : originalNativeCompactWeight n (fun i ↦ (mu i : ℂ)) = xi + C.noncompactShift)
    {t : Type} [LieRing t] [LieAlgebra ℂ t]
    (P : GKCoordinates (ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs mu) t) [P.Presentation]
    (gamma : Representations.{0} P) (weight : Module.Dual ℂ t)
    (hgamma : OrdinaryInduction.IsFineAt gamma weight)
    (f : gamma.V →ₗ[ℂ] (Fin theta.dim → ℂ)) (hf : f ≠ 0)
    (hocc : (corestrictRationalComodule (L).toCoalgHom theta.action).coact.comp f =
      (f.rTensor T).comp gamma.coact) :
    ∃ S : Finset (centralOrdinaryLineIndices (n := n) s), S.card = j ∧
      ∀ p : T →ₐ[ℂ] ℂ,
        (∀ q : Fin (n - s), q.val < s →
          (centralOrdinaryComplexFiberCoefficient s hs q).map
            (p.comp (rho).toAlgHom) = 1) →
        ∀ v : gamma.V, atPoint p gamma.coaction v =
          p ((rho) (centralOrdinarySubsetSign s hs S : O)) • v := by
  by_cases hr : 0 < (contentLevelIndexSet (signedContent mu) 0).card
  · obtain ⟨tau, sigma, F, hF, hFco, hsigma⟩ :=
      centralSelectedCompact_zeroFactor mu hmu hlen hform hc C theta xi htheta hshift
    exact centralFine_residual_signs mu hs hlen hform P gamma weight hgamma
      theta tau sigma F hF hFco hsigma hr f hf hocc
  · have hcount := (central_normal_zero_fibre_counts mu hlen hform).2.2
    have hj : j = 0 := by omega
    have hn : n = 2 * s := by omega
    refine ⟨∅, by simpa only [Finset.card_empty] using hj.symm, fun p hp v ↦ ?_⟩
    have hidentity := centralCommon_noLines_atPoint s hs mu gamma.coaction hn p hp v
    have hchi : p ((rho) (centralOrdinarySubsetSign s hs ∅ : O)) = 1 := by
      simp [centralOrdinarySubsetSign]
    rw [hchi, one_smul]
    exact hidentity

end ClassicalFPP.SectionFour
