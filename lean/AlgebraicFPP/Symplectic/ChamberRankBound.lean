import ClassicalFPP.SectionFiveQuaternionicMatrixLieAction
import ClassicalFPP.SectionFiveQuaternionicFactorHighestAllRanks
import ClassicalFPP.SectionFiveQuaternionicRationalIrreducible
import ClassicalFPP.SectionFiveQuaternionicFactorRegular
import ClassicalFPP.SectionFiveQuaternionicTotalWeights

/-! Bounds for the total diagonal weight on a compact symplectic type. -/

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

variable {r : ℕ} (τ : CompactType (quaternionicCompactCoordinateAlgebra r))
  (μ : Weight r)

theorem total_spectrum (hr : 0 < r)
    (h : OriginalCompactFactorHighest r τ (minusculeRowWeight (fun i ↦ (μ i : ℂ)))) :
    let T := quaternionicCompactMatrixAction r τ.action
      (minusculeDiagonal (fun _ : Fin r ↦ (1 : ℂ))).val
    (⨆ c : ℂ, T.eigenspace c) = ⊤ ∧ ∀ (c : ℂ) (w : Fin τ.dim → ℂ),
      w ≠ 0 → T w = c • w → c.re ≤ ∑ i : Fin r, (μ i : ℝ) := by
  rcases r with _ | p
  · exact (Nat.lt_irrefl _ hr).elim
  obtain ⟨v,hv,hc,hn⟩ := h
  letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ) (Fin τ.dim → ℂ) :=
    LieRingModule.compLieHom _ (quaternionicCompactMatrixLieHom (p + 1) τ.action)
  letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ) (Fin τ.dim → ℂ) :=
    LieModule.compLieHom _ (quaternionicCompactMatrixLieHom (p + 1) τ.action)
  letI : LieModule.IsIrreducible ℂ (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ)
      (Fin τ.dim → ℂ) := originalCompactType_symplecticIrreducible _ τ
  refine minuscule_total_spectral_bounds μ v ⟨hv,(LieModule.mem_weightSpace _ _).mpr hc,?_⟩
  intro X hX
  exact hn ⟨X,(congrArg (fun L ↦ X ∈ L)
    (chosenMinusculeStandardPositiveElement_positiveAlgebra p)).mp hX⟩

end ClassicalFPP.SectionFive.Chamber
