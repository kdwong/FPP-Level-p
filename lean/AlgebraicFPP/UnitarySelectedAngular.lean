import AlgebraicFPP.UnitaryAngularConstituent
import AlgebraicFPP.UnitaryAngularEquiv
import AlgebraicFPP.UnitaryPrincipalExistence
import AlgebraicFPP.ShiftedSimpleLie

/-! Identification of the angular constituent on the block Levi, before and after translation. -/
noncomputable section
open Langlands.HarishChandra CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

/-- The angular constituent exists independently of a given target.
Its translates realize every simple Lie module with the specified
angular character and labelled infinitesimal characters. -/
theorem exists_angular_subquotient (hd : d.IsValid) :
    ∃ Z : Representations.{0} Q.leviPair, Q.IsPrincipalSeries Z ∧
      FiniteTypeMultiplicities Z.coaction ∧
      ∃ J : HC.{0} Q.leviPairPresentation.pair, Simple J ∧ J.obj.IsSubquotient Z ∧
        ∀ u : ℝ, Q.HasAngularLine u (Q.translated u J.obj) ∧
          Q.HasBlockCharacter u (Q.translated u J.obj) ∧
          ∀ {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Q.levi →ₗ⁅ℂ⁆ Module.End ℂ V),
            (∀ N : Submodule ℂ V, (∀ X y, y ∈ N → ρ X y ∈ N) → N = ⊥ ∨ N = ⊤) →
            Q.HasAngularLine u ρ → Q.HasBlockCharacter u ρ →
            ∃ e : J.obj.V ≃ₗ[ℂ] V, ∀ X v, e (Q.translated u J.obj X v) = ρ X (e v) := by
  obtain ⟨Z,hZ⟩ := Q.exists_principal_series hd
  obtain ⟨_,J,hJ,hS,h⟩ := Q.principal_angular_constituent hd Z hZ
  have hi := (ABPTV.inCoordinates_simple Q.leviPairPresentation J).mp hJ
  refine ⟨Z,hZ,(Q.principal_compact_evaluation Z hZ).1,J,hJ,hS,fun u ↦
    ⟨(h u).1,(h u).2,?_⟩⟩
  intro V _ _ ρ hs ha hχ
  exact Q.angular_equiv (h u).2 hχ (h u).1 ha
    (simple_shifted_of_connected (Z := ABPTV.inCoordinates Q.leviPairPresentation J)
      Q.connected hi (Q.leviShift u)) hs

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
