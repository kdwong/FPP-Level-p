import ClassicalFPP.SymplecticCartanChamber
import ClassicalFPP.SectionFiveQuaternionicCompatiblePositiveCartan

/-! The full half-sum in the actual site-compatible quaternionic chamber. -/

noncomputable section

set_option maxHeartbeats 600000
set_option maxRecDepth 2048
set_option autoImplicit false

open Module LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct BigOperators

namespace ClassicalFPP.SectionFive

variable {p q : ℕ}
local notation "Idx" => Fin p ⊕ Fin q
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "H" => quaternionicFullCartan ε hε
local notation "b" => originalQuaternionicFullWeightBasis p q

private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification

/-- The chosen positive chamber orders its coordinate evaluations
strictly and positively, and weakly decreases the shifted sites. -/
theorem quaternionicContentCompatiblePositiveCartan_order
    (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β) :
    ∃ e : Fin (p + q) ≃ Idx,
      StrictAnti (fun i ↦ (b (e i)
        (quaternionicContentCompatiblePositiveCartan α β hα hβ).positiveElement).re) ∧
      (∀ i, 0 < (b i
        (quaternionicContentCompatiblePositiveCartan α β hα hβ).positiveElement).re) ∧
      Antitone (fun i ↦ Sum.elim (site α) (site β) (e i)) := by
  let C := quaternionicContentCompatiblePositiveCartan α β hα hβ
  let S := quaternionicFullCartanParameter ε hε (quaternionicSiteCoordinates α β)
  have hpos (i : Idx) : 0 < (b i S).re := by
    have hn : 0 < Sum.elim (site α) (site β) i := by
      cases i with
      | inl i => have hi := i.isLt; dsimp [site]; omega
      | inr i => have hi := i.isLt; dsimp [site]; omega
    have he : (b i S).re = quaternionicSiteCoordinates α β i := by
      simpa only [Complex.ofReal_re] using congrArg Complex.re
        (originalQuaternionicFullWeightBasis_parameter p q (quaternionicSiteCoordinates α β) i)
    have hh : 0 < quaternionicSiteCoordinates α β i := by
      change (0 : ℝ) < ((Sum.elim (site α) (site β) i : ℕ) : ℝ)
      exact_mod_cast hn
    exact he.symm ▸ hh
  have hc (γ : (H).root) (hγ : 0 < (γ.val C.positiveElement).re) :
      0 ≤ (γ.val S).re :=
    quaternionicContentCompatiblePositiveCartan_sites α β hα hβ γ
      ((C.rootBase_isPos_iff γ).mpr hγ)
  have hcard : Fintype.card Idx = p + q := by
    simpa only [Fintype.card_fin] using Fintype.card_congr
      (finSumFinEquiv : Idx ≃ Fin (p + q))
  have horder := exists_ordered_symplectic_chamber H (b)
    (originalQuaternionicFull_rootSystem_range p q) C.positiveElement S C.regular hpos hc
  rw [hcard] at horder
  obtain ⟨e, he, hp, hs⟩ := horder
  refine ⟨e, he, hp, ?_⟩
  intro i j hij
  have h := hs hij
  simp only [S, originalQuaternionicFullWeightBasis_parameter, Complex.ofReal_re,
    quaternionicSiteCoordinates] at h
  exact_mod_cast h

/-- The actual chosen full half-sum has coefficients `(N,...,1)` in
an ordering that weakly decreases the original shifted sites. -/
theorem quaternionicContentCompatiblePositiveCartan_ordered_halfSum
    (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β) :
    ∃ e : Fin (p + q) ≃ Idx,
      Antitone (fun i ↦ Sum.elim (site α) (site β) (e i)) ∧
      cartanRootHalfSum H (fun γ ↦ 0 < (γ.val
        (quaternionicContentCompatiblePositiveCartan α β hα hβ).positiveElement).re) =
        ∑ i : Fin (p + q), (((p + q : ℕ) : ℂ) - i.val) • b (e i) := by
  obtain ⟨e, he, hp, hs⟩ := quaternionicContentCompatiblePositiveCartan_order α β hα hβ
  exact ⟨e, hs, symplectic_cartanRootHalfSum_ordered H (b)
    (originalQuaternionicFull_rootSystem_range p q) e
    (quaternionicContentCompatiblePositiveCartan α β hα hβ).positiveElement he hp⟩

end ClassicalFPP.SectionFive
