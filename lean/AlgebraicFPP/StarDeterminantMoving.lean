import ClassicalFPP.SectionEightFullMoving
import ClassicalFPP.SectionEightDeterminantSites
import ClassicalFPP.SectionEightOrdinarySpectrum

/-! The ordinary inducing parameter in Lemma 8.1. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
open RationalComodule SectionEight

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {D : CompactWeightData P} {n : ℕ} [Nontrivial (Fin n)]
  {C : StarCoordinates D n} {z : Fin n → ℝ}
  (T : DiagonalChamber C z) {r δ : ℕ} (hd : n = 2*(r+1)+δ)
  {x : Fin (r+1) → ℝ} {t ε : ℤ}

local notation "twist₀" => (t:ℝ)/2

/-- The spectrum of ordinary induction records both slots of each
plane. A violation for any representative of the infinitesimal
character therefore gives a nonempty set of moving planes. -/
theorem determinant_moving (hδ : δ ≤ 1) (ht : -1 ≤ t ∧ t ≤ 1)
    (hn : ∀ i, 0 ≤ x i) (Λ : T.ordinaryCartan.DominantRealParameter)
    (hc : T.ordinaryCartan.centralCharacter (T.ordinaryParameter hd ((t:ℂ)/2) x) =
      Λ.centralCharacter) (hout : Λ.OutsideFPP) :
    ∃ I, Moving x (δ:ℝ) (twist₀) I := by
  have W := determinant_longest (n := n) (by omega) ht
  refine W.full_moving (residualOrdering hd) hδ hn T.ordinaryCartan T.basis
    T.root_range Λ (T.ordinaryParameter hd ((t:ℂ)/2) x) hc ?_ hout
  intro j
  rw [(W.full_entry (residualOrdering hd j)).1]
  have h := T.ordinary_absolute_spectrum hd hδ x (twist₀) hn j
  have he : ((twist₀ : ℝ) : ℂ) = (t:ℂ)/2 := by push_cast <;> rfl
  rw [he] at h
  exact h

end ClassicalFPP.ABPTV
