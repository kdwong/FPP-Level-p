import SharedGK.Modules.Basic
import AlgebraicFPP.UnitarySelectedAngular
import AlgebraicFPP.SubquotientTransport
import AlgebraicFPP.CoverLieEquivalence
import AlgebraicFPP.Symplectic.BlockPrincipalQuotient

/-! The angular constituent at trace translation zero. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1080000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.UnitaryMatrixCoordinates.BlockInductionCoordinates

open SectionFour SectionTen RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]

open Representations


variable (Q : C.BlockInductionCoordinates d B D)

/-- Membership in the prescribed principal series follows from the
angular line and the labelled block characters. Neither generation by
the angular line nor a quotient map from the full series is needed. -/
theorem angular_subquotient (hd : d.IsValid)
    (X : Representations.{0} Q.leviPair) (hi : X.IsIrreducible)
    (ha : Q.HasAngularLine 0 X.action) (hχ : Q.HasBlockCharacter 0 X.action) :
    ∃ Z : Representations.{0} Q.leviPair, Q.IsPrincipalSeries Z ∧
      Representations.IsSubquotient X Z := by
  obtain ⟨Z,hZ,_,J,_,hJ,h⟩ := Q.exists_angular_subquotient hd
  have hs (N : Submodule ℂ X.V) (hn : ∀ x v, v ∈ N → X.action x v ∈ N) :
      N = ⊥ ∨ N = ⊤ := by
    apply simple_shifted_of_connected (Z := X) Q.connected hi 0 N
    intro x v hv
    change X.action x v + (0 : ℂ) • v ∈ N
    rw [zero_smul,add_zero]
    exact hn x v hv
  obtain ⟨f,hf⟩ := (h 0).2.2 X.action hs ha hχ
  let T := ABPTV.inCoordinates Q.leviPairPresentation J
  have hm (x : Q.levi) (v : T.V) : f (T.action x v) = X.action x (f v) := by
    simpa only [Q.translated_apply,Complex.ofReal_zero,neg_zero,zero_mul,zero_smul,add_zero]
      using hf x v
  letI : FiniteDimensional ℂ g := (inferInstance : P.Presentation).pair.finite
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) :=
    FiniteDimensional.of_injective Q.leviPair.inclusion.toLinearMap Q.leviPairPresentation.injective
  have he : T ≅ X := isoOfLinearEquiv f
    (Representations.intertwines_of_lie Q.connected T X f.toLinearMap hm)
  have hJ' : Representations.IsSubquotient T Z := by
    obtain ⟨S,i,q,hi,hq⟩ := hJ
    letI := hi
    letI := hq
    exact ⟨S,i,q,Langlands.HarishChandra.GK.injective i,Langlands.HarishChandra.GK.surjective q⟩
  exact ⟨Z,hZ,Representations.IsSubquotient.of_isos (X := T) hJ' he (Iso.refl Z)⟩

end ClassicalFPP.UnitaryMatrixCoordinates.BlockInductionCoordinates
