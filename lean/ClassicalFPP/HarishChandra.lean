import SharedGK.Basic
import ClassicalFPP.ClassicalGroup
import LanglandsLean.RepresentationTheory.RealCoveringGroups.InfinitesimalCharacters
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Hom
import TauCeti.Algebra.Coalgebra.Subcomodule.Finite

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ g₀ V : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀]
  [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [AddCommGroup V] [Module ℂ V]

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ A

/-- A complex rational representation of the compact algebraic group is
a right comodule for its complex coordinate algebra. -/
abbrev RationalRepresentation (A₀ : Type*) [CommRing A₀] [HopfAlgebra ℝ A₀]
    (V : Type*) [AddCommGroup V] [Module ℂ V] :=
  TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) V

/-- Coordinates of the ambient algebraic Harish–Chandra pair. -/
abbrev CartanPair.pairCoordinates (P : CartanPair A₀ g₀) :
    PairCoordinates (ℂ ⊗[ℝ] A₀) (ℂ ⊗[ℝ] g₀) where
  inclusion := P.inclusion
  adjoint := P.adjoint

abbrev HasFiniteMultiplicities (ρ : RationalRepresentation A₀ V) : Prop :=
  FiniteTypeMultiplicities ρ

/-- A Harish–Chandra action on a specified complex vector space. -/
structure HarishChandraAction (P : CartanPair A₀ g₀) (V : Type*) [AddCommGroup V] [Module ℂ V] where
  compactAction : RationalRepresentation A₀ V
  lieAction : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V
  harishChandra : P.pairCoordinates.HarishChandra compactAction lieAction

namespace HarishChandraAction

variable {P : CartanPair A₀ g₀} (X : HarishChandraAction P V)

abbrev toGKModule : GKModule P.pairCoordinates where
  V := ModuleCat.of ℂ V
  action := X.lieAction
  coaction := X.compactAction
  compatible := ((P.pairCoordinates.harishChandra_iff _ _).mp X.harishChandra).1

theorem admissible : HasFiniteMultiplicities X.compactAction :=
  ((P.pairCoordinates.harishChandra_iff _ _).mp X.harishChandra).2.1

theorem finitelyGenerated :
    Langlands.RealCoveringGroups.IsFinitelyGeneratedLieAction X.lieAction :=
  ((P.pairCoordinates.harishChandra_iff _ _).mp X.harishChandra).2.2

theorem agreesOnLieK :
    letI := X.compactAction
    ∀ D : 𝔨, X.lieAction (P.inclusion D) =
      TauCeti.Comodule.coactComponent (tangentFunctional A D) :=
  X.toGKModule.differential

theorem adjointCompatible :
    letI := P.adjoint
    letI := X.compactAction
    letI := TauCeti.Comodule.tensor ℂ A 𝔤 V
    ∃ f : TauCeti.Comodule.Hom ℂ A (𝔤 ⊗[ℂ] V) V,
      f.toLinearMap = TensorProduct.lift X.lieAction.toLinearMap :=
  X.toGKModule.covariance

/-- Every vector belongs to a finite-dimensional rational compact
subrepresentation by the finiteness theorem for comodules over a field. -/
theorem locallyFinite (v : V) :
    letI := X.compactAction
    ∃ S : TauCeti.Subcomodule ℂ A V, FiniteDimensional ℂ S.toSubmodule ∧ v ∈ S := by
  let _ := X.compactAction
  exact TauCeti.Subcomodule.exists_finite_subcomodule_mem v

/-- Irreducibility is simultaneous stability under the coaction and the
Lie algebra action. -/
abbrev IsIrreducible : Prop := X.toGKModule.IsIrreducible

/-- Evaluation of the coaction at a real point of the compact algebraic group. -/
def actAtRealPoint (k : A₀ →ₐ[ℝ] ℝ) : V →ₗ[ℂ] V :=
  letI := X.compactAction
  TauCeti.Comodule.coactComponent (complexPoint A₀ k).toLinearMap

/-- A Hermitian form invariant under the real points and infinitesimally
invariant under the real Lie algebra. -/
abbrev InvariantHermitianForm :=
  {h : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ //
    h.IsSymm ∧
    (∀ (k : A₀ →ₐ[ℝ] ℝ) v w, h (X.actAtRealPoint k v) (X.actAtRealPoint k w) = h v w) ∧
    (∀ (Y : g₀) v w,
      h (X.lieAction (1 ⊗ₜ[ℝ] Y) v) w + h v (X.lieAction (1 ⊗ₜ[ℝ] Y) w) = 0)}

namespace InvariantHermitianForm

variable {X} (H : X.InvariantHermitianForm)

abbrev toForm : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ := H.val

abbrev Nondegenerate : Prop := H.toForm.Nondegenerate

/-- Strict positivity of the real diagonal values of an invariant Hermitian form. -/
def PositiveDefinite : Prop :=
  ∀ v : V, v ≠ 0 → 0 < (H.toForm v v).re

/-- Positive definite forms have zero radical on both sides. -/
theorem nondegenerate_of_positiveDefinite (h : H.PositiveDefinite) : H.Nondegenerate := by
  constructor
  · intro v hv
    by_contra hn
    simpa only [hv v, Complex.zero_re, lt_self_iff_false] using h v hn
  · intro v hv
    by_contra hn
    simpa only [hv v, Complex.zero_re, lt_self_iff_false] using h v hn

end InvariantHermitianForm

/-- The algebraic Harish--Chandra module admits a positive definite invariant form. -/
def IsUnitarizable : Prop := ∃ H : X.InvariantHermitianForm, H.PositiveDefinite

abbrev HasInfinitesimalCharacter
    (χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ 𝔤) →ₐ[ℂ] ℂ) : Prop :=
  Langlands.RealCoveringGroups.HasInfinitesimalCharacter X.lieAction χ

end HarishChandraAction
end ClassicalFPP
