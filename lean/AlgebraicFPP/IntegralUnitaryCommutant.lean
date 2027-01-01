import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneStandardFactors
import ClassicalFPP.UnitaryPairDecomposition
import ClassicalFPP.CompactCoalgebraDecomposition

/-! The zero-parameter inner induction in §6.3 is a unitarizable
Harish–Chandra module. The two conditions on its commutant then follow
from admissibility and the orthogonal complement of a submodule. -/

noncomputable section
open CategoryTheory
set_option autoImplicit false
set_option Elab.async false

namespace ClassicalFPP.SectionSix
open Representations RationalComodule

variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates A g} [ρ : P.Presentation] {V : Representations.{0} P}

def UnitaryInduction (V : Representations.{0} P) : Prop :=
  V.IsHarishChandra ∧ ∃ γ : PairConjugation P, V.IsUnitarizable γ

theorem UnitaryInduction.commutant (h : UnitaryInduction V) :
    SectionSeven.MixedFrame.ZeroCommutant V := by
  obtain ⟨hv,γ,hu⟩ := h
  have ha : V.CompactAdmissible := V.finite_compactHom hv
  obtain ⟨D⟩ := nonempty_finiteCoalgebraDecomposition ρ.separates ρ.linearReductivity
  letI := D.decidable
  refine ⟨finite_endomorphisms_of_generators ha (V.isHarishChandra_iff.mp hv).1,?_⟩
  intro X i hi
  exact exists_retraction_of_unitary γ ρ.separates ρ.preservesBracket D.summand
    D.internal D.finite D.trivial D.trivial_eq hu ha i hi

#print axioms UnitaryInduction.commutant
end ClassicalFPP.SectionSix
