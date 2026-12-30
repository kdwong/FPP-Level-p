import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.SectionSevenCoveredPosition
import ClassicalFPP.SectionSevenNeighbors
import ClassicalFPP.SectionSixFactorTransfer

/-! Orthogonal vector neighbours in the whole module and in a selected Levi product. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionFive (CompactRealization ResidualSigns)
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2048
open ClassicalFPP.SectionSix
namespace ClassicalFPP.SectionSeven
variable {a b ε δ : ℕ}

section Pair

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} [ρP : P.pairCoordinates.Presentation] {D : CompactWeightData P} {X : HC.{0} ρP.pair}
  (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h))

/-- Coordinates on the genuine compact weight lattice. -/
def shiftedRows (w : Fin a → ℤ) (w' : Fin b → ℤ) : Dual ℂ D.h :=
  realCoordinateWeightMap e (Sum.elim (fun i ↦ (w i : ℝ) + 1 / 2)
    (fun j ↦ (w' j : ℝ) + 1 / 2))

def spinRows (α : Weight a) (β : Weight b) : Dual ℂ D.h :=
  shiftedRows e (fun i ↦ α i) (fun j ↦ β j)

theorem real_shiftedRows (hr : RealRows e)
    {B : Type} [CommRing B] [HopfAlgebra ℂ B] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
    (C : BottomLayerCartan D Q) (w : Fin a → ℤ) (w' : Fin b → ℤ) :
    C.IsRealWeight (shiftedRows e w w') := by
  have eq : shiftedRows e w w' =
      (1 / 2 : ℝ) • signedRows e (fun i ↦ 2 * w i + 1) (fun j ↦ 2 * w' j + 1) := by
    rw [shiftedRows, signedRows, ← map_smul]
    congr 1
    funext i
    cases i <;> simp <;> ring
  rw [eq]
  intro T Y h
  rw [LinearMap.smul_apply, Complex.real_smul, Complex.mul_im]
  simp [hr C _ _ T Y h]

/-- The compact tensor rule for the defining modules in the two
half-integral rows. Only the indicated inclusions are required. -/
def SpinVectorRule (ε δ : ℕ) : Prop :=
  ∀ (α : Weight a) (β : Weight b) (μ : CompactType A), Antitone α → Antitone β →
    D.IsHighestWeight μ (spinRows e α β) →
    ∀ w w', Neighbor ε α w → Neighbor δ β w' →
      ∃ τ, D.IsHighestWeight τ (shiftedRows e w w') ∧ D.IsNeighbor μ τ

/-- Passage from a single retained factor to the full first noncompact
level. The sign of the common nonzero multiplier is immaterial. -/
theorem spin_factor_indefinite {A' l : Type} [CommRing A'] [HopfAlgebra ℝ A']
    [LieRing l] [LieAlgebra ℂ l] {R : GKCoordinates (ℂ ⊗[ℝ] A') l} [R.Presentation]
    {γ : PairConjugation R} {J : Representations.{0} R} {U T : CompactType A'}
    {μ : CompactType A} {α : Weight a} {β : Weight b}
    {w : Fin a → ℤ} {w' : Fin b → ℤ} {h23 : ABPTV.Theorem23Statement P}
    (hr : RealRows e) (rule : SpinVectorRule e ε δ)
    (hα : Antitone α) (hβ : Antitone β)
    (hμ : D.IsHighestWeight μ (spinRows e α β))
    (hlow : D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ)
    (H : ABPTV.InvariantHermitianForm ρP X) (hH : H.Nondegenerate)
    (hw : Neighbor ε α w) (hw' : Neighbor δ β w')
    (hJ : J.IsIrreducible) (hadm : J.IsHarishChandra) (pts : CompactRealization γ)
    (hpos : SpinPosition D X μ (spinRows e α β)
      (shiftedRows e w w' - spinRows e α β) h23 γ J U T)
    (hs : ResidualSigns γ J U T) :
    IndefiniteOn H.toForm (ABPTV.firstLevel ρP D X) := by
  obtain ⟨τ, hτ, hn⟩ := rule α β μ hα hβ hμ w w' hw hw'
  have eq : spinRows e α β + (shiftedRows e w w' - spinRows e α β) =
      shiftedRows e w w' := by abel
  apply hpos.indefinite H hH hlow hJ (J.admissible hadm) pts hs
  · intro B _ _ Q _ C
    rw [eq]
    exact compactDominant_of_real_highest C (real_shiftedRows e hr C _ _) hτ
  rw [eq]
  exact ⟨τ, hτ, hn⟩

end Pair
end ClassicalFPP.SectionSeven
