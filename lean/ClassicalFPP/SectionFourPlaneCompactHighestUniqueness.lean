import ClassicalFPP.SectionFourPlaneOriginalTransition
import ClassicalFPP.SectionFourPlaneCanonicalCompactType
import TauCeti.Algebra.Lie.Sl2.Classification
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteRepresentationIrreducibility
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecialOrthogonalConnected

/-! Uniqueness of smooth irreducible special-orthogonal compact types
from their primitive highest weights. -/

noncomputable section
open Representation Langlands.RealCoveringGroups
open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance highestUniquenessReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance highestUniquenessTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

local notation "Iₖ" => 𝓘(ℝ, planeCompactRealModel)

variable {U W : Type*}
  [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
  [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
  (τ : Representation ℂ planeCompactGroup U)
  (hτ : IsSmoothFiniteRepresentation (I := Iₖ) inferInstance τ)
  [Representation.IsIrreducible τ]
  (σ : Representation ℂ planeCompactGroup W)
  (hσ : IsSmoothFiniteRepresentation (I := Iₖ) inferInstance σ)
  [Representation.IsIrreducible σ]

/-- Two smooth irreducible representations of the original `SO(3)` with
primitive vectors of the same highest weight are isomorphic as group
representations. -/
theorem planeCompact_equiv_of_primitive (k : ℕ) (u : U) (w : W) :
    letI : LieRingModule compactLie U := LieRingModule.compLieHom U (planeCompactDifferential τ hτ)
    letI : LieModule ℂ compactLie U := LieModule.compLieHom U (planeCompactDifferential τ hτ)
    letI : LieRingModule compactLie W := LieRingModule.compLieHom W (planeCompactDifferential σ hσ)
    letI : LieModule ℂ compactLie W := LieModule.compLieHom W (planeCompactDifferential σ hσ)
    ∀ (P : compact_sl2.HasPrimitiveVectorWith u (2 * (k : ℂ)))
      (P' : compact_sl2.HasPrimitiveVectorWith w (2 * (k : ℂ))),
      ∃ f : U ≃ₗ[ℂ] W, ∀ g x, f (τ g x) = σ g (f x) := by
  letI : LieRingModule compactLie U := LieRingModule.compLieHom U (planeCompactDifferential τ hτ)
  letI : LieModule ℂ compactLie U := LieModule.compLieHom U (planeCompactDifferential τ hτ)
  letI : LieRingModule compactLie W := LieRingModule.compLieHom W (planeCompactDifferential σ hσ)
  letI : LieModule ℂ compactLie W := LieModule.compLieHom W (planeCompactDifferential σ hσ)
  intro P P'
  letI : LieModule.IsIrreducible ℂ compactLie U := planeCompactDifferential_irreducible τ hτ
  letI : LieModule.IsIrreducible ℂ compactLie W := planeCompactDifferential_irreducible σ hσ
  obtain ⟨F⟩ := TauCeti.nonempty_lieModuleEquiv_of_hasPrimitiveVectorWith
    (n := 2 * k) compact_sl2_spans
    (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using P)
    (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using P')
  let f : U ≃ₗ[ℂ] W := F.toLinearEquiv
  have hdiff (X : GroupLieAlgebra Iₖ planeCompactGroup) (x : U) :
      f (finiteRepresentationDifferential inferInstance τ hτ X x) =
        finiteRepresentationDifferential inferInstance σ hσ X (f x) := by
    rw [planeCompactDifferential_real τ hτ, planeCompactDifferential_real σ hσ]
    change F ⁅planeCompactLieEquiv ((1 : ℂ) ⊗ₜ[ℝ] X), x⁆ =
      ⁅planeCompactLieEquiv ((1 : ℂ) ⊗ₜ[ℝ] X), F x⁆
    exact F.map_lie _ _
  letI : ConnectedSpace planeCompactGroup :=
    (pathConnectedSpace_standardSpecialOrthogonal (J := Fin 3)).connectedSpace
  exact ⟨f, isIntertwining_of_finiteRepresentationDifferential
    inferInstance inferInstance τ σ hτ hσ f.toLinearMap hdiff⟩

/-- A smooth irreducible special-orthogonal type of dimension `2k+1`
has a primitive vector of highest weight `2k` for its actual differential. -/
theorem planeCompact_existsPrimitive_of_finrank (k : ℕ)
    (hdim : Module.finrank ℂ U = 2 * k + 1) :
    letI : LieRingModule compactLie U := LieRingModule.compLieHom U (planeCompactDifferential τ hτ)
    letI : LieModule ℂ compactLie U := LieModule.compLieHom U (planeCompactDifferential τ hτ)
    ∃ u : U, compact_sl2.HasPrimitiveVectorWith u (2 * (k : ℂ)) := by
  letI : LieRingModule compactLie U := LieRingModule.compLieHom U (planeCompactDifferential τ hτ)
  letI : LieModule ℂ compactLie U := LieModule.compLieHom U (planeCompactDifferential τ hτ)
  letI : LieModule.IsIrreducible ℂ compactLie U := planeCompactDifferential_irreducible τ hτ
  obtain ⟨n, ⟨u, Pu⟩, _⟩ :=
    TauCeti.existsUnique_nat_hasPrimitiveVectorWith (M := U) compact_sl2_spans
  have hnfin : Module.finrank ℂ U = n + 1 :=
    TauCeti.finrank_eq_of_hasPrimitiveVectorWith_of_eq_top compact_sl2_spans Pu
  have hn : n = 2 * k := by omega
  subst n
  exact ⟨u, by simpa only [Nat.cast_mul, Nat.cast_ofNat] using Pu⟩

/-- Every smooth irreducible special-orthogonal representation with a
primitive vector of weight `2k` is isomorphic to the constituent constructed
in the `k`th symmetric power of the defining representation. -/
theorem exists_planeCompactHighest_equiv (k : ℕ) (u : U) :
    letI : LieRingModule compactLie U := LieRingModule.compLieHom U (planeCompactDifferential τ hτ)
    letI : LieModule ℂ compactLie U := LieModule.compLieHom U (planeCompactDifferential τ hτ)
    ∀ (P : compact_sl2.HasPrimitiveVectorWith u (2 * (k : ℂ))),
      ∃ (R : Representation ℂ planeCompactGroup (Sym[ℂ]^k (Fin 3 → ℂ)))
        (hS : Module.Finite ℂ (Sym[ℂ]^k (Fin 3 → ℂ)))
        (hs : IsSmoothFiniteRepresentation (I := Iₖ) hS R)
        (Q : Subrepresentation R),
        IsSimpleOrder (Subrepresentation Q.toRepresentation) ∧
        Module.finrank ℂ Q.toSubmodule = 2 * k + 1 ∧
        ∃ f : U ≃ₗ[ℂ] Q.toSubmodule,
          ∀ g x, f (τ g x) = Q.toRepresentation g (f x) := by
  letI : LieRingModule compactLie U := LieRingModule.compLieHom U (planeCompactDifferential τ hτ)
  letI : LieModule ℂ compactLie U := LieModule.compLieHom U (planeCompactDifferential τ hτ)
  intro P
  obtain ⟨R, hS, hs, Q, hQ, hdim, v, hv0, _, hvH, hvE⟩ :=
    exists_planeCompactPrimitiveType k
  letI : AddCommGroup Q.toSubmodule :=
    { (Submodule.addCommGroup Q.toSubmodule) with
      toAddCommMonoid := Submodule.addCommMonoid Q.toSubmodule }
  letI : Module.Finite ℂ (Sym[ℂ]^k (Fin 3 → ℂ)) := hS
  letI : Module.Finite ℂ Q.toSubmodule := inferInstance
  letI : IsSimpleOrder (Subrepresentation
    (Q.toRepresentation : Representation ℂ planeCompactGroup Q.toSubmodule)) := hQ
  let hQsm := planeRestrictedSmooth k R hS hs Q
  have P' := planeCompactPrimitive_for_transition k R hS hs Q v hv0 hvH hvE
  obtain ⟨f, hf⟩ := planeCompact_equiv_of_primitive τ hτ Q.toRepresentation hQsm k u v P P'
  exact ⟨R, hS, hs, Q, hQ, hdim, f, hf⟩

include hτ in
/-- A smooth irreducible original `SO(3)` representation of dimension
`2k+1` is isomorphic, as a group representation, to the constructed
symmetric-power constituent. -/
theorem exists_planeCompactHighest_equiv_of_finrank (k : ℕ)
    (hdim : Module.finrank ℂ U = 2 * k + 1) :
    ∃ (R : Representation ℂ planeCompactGroup (Sym[ℂ]^k (Fin 3 → ℂ)))
      (hS : Module.Finite ℂ (Sym[ℂ]^k (Fin 3 → ℂ)))
      (hs : IsSmoothFiniteRepresentation (I := Iₖ) hS R)
      (Q : Subrepresentation R),
        IsSimpleOrder (Subrepresentation Q.toRepresentation) ∧
        Module.finrank ℂ Q.toSubmodule = 2 * k + 1 ∧
        ∃ f : U ≃ₗ[ℂ] Q.toSubmodule,
          ∀ g x, f (τ g x) = Q.toRepresentation g (f x) := by
  obtain ⟨u, P⟩ := planeCompact_existsPrimitive_of_finrank τ hτ k hdim
  exact exists_planeCompactHighest_equiv τ hτ k u P

end ClassicalFPP.SectionFour.RealPlane
