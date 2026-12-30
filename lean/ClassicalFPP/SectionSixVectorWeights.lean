import ClassicalFPP.SectionSixContents
import ClassicalFPP.SectionFiveMinusculeRoots
import ClassicalFPP.SectionSixRealWeightCoordinates
import ClassicalFPP.RationalFirstLevel

/-! The compact vector tensor rule and dominance in the original orthogonal rows. -/

noncomputable section
open LieAlgebra Module Langlands.RealCoveringGroups
open ClassicalFPP.SectionFive (minusculeShift)
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 2048

namespace ClassicalFPP.SectionSix
variable {a b ε δ : ℕ}

/-- Dominance for SO(2a+ε). In even dimension the last entry may have
either sign. In dimension two the condition is empty. -/
def DominantRow (ε : ℕ) (w : Fin a → ℤ) : Prop :=
  (∀ i j, i < j → |w j| ≤ w i) ∧ (ε = 1 → ∀ i, 0 ≤ w i)

theorem dominantRow_of_nonneg {w : Fin a → ℤ} (ha : Antitone w) (hn : ∀ i, 0 ≤ w i) :
    DominantRow ε w :=
  ⟨fun i j hij ↦ by rw [abs_of_nonneg (hn j)]; exact ha hij.le, fun _ ↦ hn⟩

/-- The permitted neighbours in tensor product with the defining module.
The second alternative includes the trivial defining representation of SO(1). -/
def VectorNeighbor (ε : ℕ) (α : Weight a) (w : Fin a → ℤ) : Prop :=
  ((∃ i, w = minusculeShift α i) ∧ DominantRow ε w) ∨
  (ε = 1 ∧ (∀ i, 0 < α i) ∧ w = fun j ↦ (α j : ℤ))

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} {D : CompactWeightData P}
variable (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h))

def signedRows (w : Fin a → ℤ) (w' : Fin b → ℤ) : Dual ℂ D.h :=
  realCoordinateWeightMap e (Sum.elim (fun i ↦ (w i : ℝ)) (fun j ↦ (w' j : ℝ)))

def integralRows (α : Weight a) (β : Weight b) : Dual ℂ D.h :=
  signedRows e (fun i ↦ α i) (fun j ↦ β j)

/-- The vector tensor rule for the compact product, in the original
weight coordinates. Only occurrence in the tensor product is required. -/
def OrthogonalVectorRule (ε δ : ℕ) : Prop :=
  ∀ (α : Weight a) (β : Weight b) (μ : CompactType A), Antitone α → Antitone β →
    D.IsHighestWeight μ (integralRows e α β) →
    ∀ w w', VectorNeighbor ε α w → VectorNeighbor δ β w' →
      ∃ τ, D.IsHighestWeight τ (signedRows e w w') ∧ D.IsNeighbor μ τ

end ClassicalFPP.SectionSix
