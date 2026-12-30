import ClassicalFPP.ExternalUnitarySignatures

/-! Directional signatures on the actual unitary joint module. -/

noncomputable section
open scoped TensorProduct

namespace ClassicalFPP.UnitarySignatureContext

universe u

variable {A₀ g : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A₀) g} [P.Presentation] {p q : ℕ}
  (F : UnitarySignatureContext P p q)

/-- A lowest compact type of the actual module, with respect to the
prescribed unitary compact norm and including all equality cases. -/
def IsLowestOnModule (Y : Representations.{u} P) (μ : UnitaryWeight p q) : Prop :=
  ∃ hμ : μ.IsDominantIntegral, (F.compactType μ hμ).Occurs Y.coaction ∧
    ∀ (ν : UnitaryWeight p q) (hν : ν.IsDominantIntegral),
      (F.compactType ν hν).Occurs Y.coaction → μ.cost ≤ ν.cost

/-- Positivity on the entire prescribed compact isotypic space of an
actual unitary joint module, with occurrence required explicitly. -/
def PositiveOnModule (Y : Representations.{u} P)
    (H : Y.InvariantHermitianForm F.conjugation) (μ : UnitaryWeight p q) : Prop :=
  ∃ hμ : μ.IsDominantIntegral, (F.compactType μ hμ).Occurs Y.coaction ∧
    ∀ v ∈ (F.compactType μ hμ).isotypic Y.coaction,
      v ≠ 0 → 0 < (H.toForm v v).re

/-- A negative vector in the entire prescribed compact isotypic space
of an actual unitary joint module. -/
def NegativeOnModule (Y : Representations.{u} P)
    (H : Y.InvariantHermitianForm F.conjugation) (τ : UnitaryWeight p q) : Prop :=
  ∃ hτ : τ.IsDominantIntegral,
    ∃ v ∈ (F.compactType τ hτ).isotypic Y.coaction, (H.toForm v v).re < 0

/-- A directional witness on an actual unitary joint module consists of a
negative shifted compact type and occurrence in the directional tensor product. -/
def DirectionalWitnessOnModule (Y : Representations.{u} P)
    (H : Y.InvariantHermitianForm F.conjugation) (μ : UnitaryWeight p q)
    (ε : UnitaryDirection) (i : Fin p) (j : Fin q) : Prop :=
  F.NegativeOnModule Y H (μ.shift ε i j) ∧
    F.IsDirectionalNeighbor μ (μ.shift ε i j) ε

theorem isLowestOnModule_representation_iff (d : UnitaryBlockDatum p q)
    (μ : UnitaryWeight p q) :
    F.IsLowestOnModule (F.representation d) μ ↔ F.IsLowest d μ := Iff.rfl

theorem positiveOnModule_representation_iff (d : UnitaryBlockDatum p q)
    (H : (F.representation d).InvariantHermitianForm F.conjugation)
    (μ : UnitaryWeight p q) :
    F.PositiveOnModule (F.representation d) H μ ↔ F.PositiveOn d H μ := Iff.rfl

theorem negativeOnModule_representation_iff (d : UnitaryBlockDatum p q)
    (H : (F.representation d).InvariantHermitianForm F.conjugation)
    (τ : UnitaryWeight p q) :
    F.NegativeOnModule (F.representation d) H τ ↔ F.NegativeOn d H τ := Iff.rfl

theorem directionalWitnessOnModule_representation_iff (d : UnitaryBlockDatum p q)
    (H : (F.representation d).InvariantHermitianForm F.conjugation)
    (ε : UnitaryDirection) (i : Fin p) (j : Fin q) :
    F.DirectionalWitnessOnModule (F.representation d) H d.lowestWeight ε i j ↔
      F.DirectionalWitness d H ε i j := Iff.rfl

end ClassicalFPP.UnitarySignatureContext
