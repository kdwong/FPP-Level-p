import SharedGK.PairData

/-! Joint actions of an algebraic Harish–Chandra pair. -/

noncomputable section

open Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A g V : Type*} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V]

namespace PairCoordinates

variable (P : PairCoordinates A g) (c : TauCeti.Comodule ℂ A V)
  (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V)

/-- Compatibility of the two actions. -/
def Compatible : Prop :=
  match P.realization with
  | .algebraic R => IsGKModule R.pair (R.action c) σ
  | .schematic _ => P.Equations c σ

/-- The Harish–Chandra condition, with finiteness for the entire compact group. -/
def HarishChandra : Prop :=
  match P.realization with
  | .algebraic R => IsHarishChandraModule R.pair (R.action c) σ
  | .schematic _ =>
    P.Equations c σ ∧ FiniteTypeMultiplicities c ∧ IsFinitelyGeneratedLieAction σ

theorem compatible_iff : P.Compatible c σ ↔ P.Equations c σ := by
  unfold Compatible
  cases P.realization with
  | algebraic R => exact R.isGKModule_iff c σ
  | schematic _ => rfl

theorem harishChandra_iff : P.HarishChandra c σ ↔
    P.Compatible c σ ∧ FiniteTypeMultiplicities c ∧ IsFinitelyGeneratedLieAction σ := by
  unfold HarishChandra Compatible
  cases P.realization with
  | algebraic R =>
    exact and_congr_right fun _ ↦ and_congr_left fun _ ↦ R.multiplicities_iff c
  | schematic _ => rfl

variable {P} (R : P.toGKCoordinates.Presentation)

theorem compatible_iff_isGKModule :
    P.Compatible c σ ↔ IsGKModule R.pair (R.action c) σ :=
  (P.compatible_iff c σ).trans (R.isGKModule_iff c σ).symm

theorem harishChandra_iff_isHarishChandraModule :
    P.HarishChandra c σ ↔ IsHarishChandraModule R.pair (R.action c) σ := by
  rw [P.harishChandra_iff, P.compatible_iff_isGKModule c σ R, ← R.multiplicities_iff c]
  rfl

end PairCoordinates

/-- The rational compact action is stored by its unique coaction. The Lie
action and compatibility are on the same complex vector space. -/
structure GKModule (P : PairCoordinates A g) where
  V : ModuleCat.{u} ℂ
  action : g →ₗ⁅ℂ⁆ Module.End ℂ V
  coaction : TauCeti.Comodule ℂ A V
  compatible : P.Compatible coaction action

namespace GKModule

variable {P : PairCoordinates A g} (X : GKModule.{u} P)

abbrev coact : X.V →ₗ[ℂ] X.V ⊗[ℂ] A := X.coaction.coact

theorem differential :
    letI := X.coaction
    ∀ D, X.action (P.inclusion D) =
      TauCeti.Comodule.coactComponent (tangentFunctional A D) :=
  ((P.compatible_iff _ _).mp X.compatible).1

theorem covariance :
    letI := P.adjoint
    letI := X.coaction
    letI := TauCeti.Comodule.tensor ℂ A g X.V
    ∃ f : TauCeti.Comodule.Hom ℂ A (g ⊗[ℂ] X.V) X.V,
      f.toLinearMap = TensorProduct.lift X.action.toLinearMap :=
  ((P.compatible_iff _ _).mp X.compatible).2

/-- Construction by the coproduct and infinitesimal equations. -/
@[instance_reducible] def ofCoaction (V : ModuleCat.{u} ℂ)
    (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V) (c : TauCeti.Comodule ℂ A V)
    (hd : letI := c
      ∀ D, σ (P.inclusion D) = TauCeti.Comodule.coactComponent (tangentFunctional A D))
    (hc : letI := P.adjoint
      letI := c
      letI := TauCeti.Comodule.tensor ℂ A g V
      ∃ f : TauCeti.Comodule.Hom ℂ A (g ⊗[ℂ] V) V,
        f.toLinearMap = TensorProduct.lift σ.toLinearMap) : GKModule.{u} P :=
  ⟨V, σ, c, (P.compatible_iff _ _).mpr ⟨hd, hc⟩⟩

abbrev IsHarishChandra : Prop := P.HarishChandra X.coaction X.action

theorem isHarishChandra_iff :
    X.IsHarishChandra ↔ IsFinitelyGeneratedLieAction X.action ∧
      FiniteTypeMultiplicities X.coaction := by
  rw [IsHarishChandra, P.harishChandra_iff, and_iff_right X.compatible, and_comm]

theorem admissible (h : X.IsHarishChandra) : FiniteTypeMultiplicities X.coaction :=
  (X.isHarishChandra_iff.mp h).2

/-- Every finite-dimensional rational source has finite multiplicity. -/
theorem finite_compactHom (h : X.IsHarishChandra) (T : Type*) [AddCommGroup T]
    [Module ℂ T] [Module.Finite ℂ T] (d : TauCeti.Comodule ℂ A T) :
    letI := d
    letI := X.coaction
    Module.Finite ℂ (TauCeti.Comodule.Hom ℂ A T X.V) :=
  RationalComodule.finite_hom_finite_source X.coaction (X.admissible h) T d

abbrev IsIrreducible : Prop := JointlySimple X.coaction X.action

variable (R : P.toGKCoordinates.Presentation)

theorem isGKModule : IsGKModule R.pair (R.action X.coaction) X.action :=
  (P.compatible_iff_isGKModule _ _ R).mp X.compatible

theorem isHC : X.IsHarishChandra ↔ IsHarishChandraModule R.pair (R.action X.coaction) X.action :=
  P.harishChandra_iff_isHarishChandraModule _ _ R

theorem simple_iff :
    X.IsIrreducible ↔ IsSimpleModule (jointActionAlgebra (R.action X.coaction) X.action) X.V :=
  (R.simple_iff X.coaction X.action).symm

/-- For irreducible joint actions admissibility suffices. -/
theorem isHC_iff_of_simple (R : P.toGKCoordinates.Presentation) (hs : X.IsIrreducible) :
    X.IsHarishChandra ↔ FiniteTypeMultiplicities X.coaction := by
  rw [X.isHC R, isHarishChandraModule_iff_of_simple _ _ _ ((X.simple_iff R).mp hs),
    and_iff_right (X.isGKModule R), R.multiplicities_iff]

end GKModule
end ClassicalFPP
