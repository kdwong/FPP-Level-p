import AlgebraicFPP.Symplectic.BlockPrincipalQuotient
import AlgebraicFPP.Symplectic.ConnectedSimpleQuotient
import AlgebraicFPP.UnitaryLanglandsMaps
import AlgebraicFPP.UnitaryBlockConnected
import AlgebraicFPP.CoverLieEquivalence

/-! A nonzero map to a simple block module at trace translation zero. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1080000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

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

/-- For the ordinary block pair, the nonzero Lie map at translation zero
is a quotient in the rational category. Only the target is assumed simple. -/
theorem principal_of_langlands_map (h : C.BlockLanglandsMaps) (hd : d.IsValid)
    (X : Representations.{0} Q.leviPair) (hi : X.IsIrreducible)
    (ha : Q.HasAngularLine 0 X.action) (hχ : Q.HasBlockCharacter 0 X.action) :
    Q.PrincipalQuotient X := by
  let U := Q.leviPairPresentation
  letI := U.pair.finite
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) :=
    FiniteDimensional.of_injective Q.leviPair.inclusion.toLinearMap U.injective
  have hs (N : Submodule ℂ X.V) (hn : ∀ x v, v ∈ N → X.action x v ∈ N) : N = ⊥ ∨ N = ⊤ := by
    letI : LieRingModule Q.levi X.V := LieRingModule.compLieHom X.V X.action
    letI : LieModule ℂ Q.levi X.V := LieModule.compLieHom X.V X.action
    letI : LieModule.IsIrreducible ℂ Q.levi X.V :=
      X.lieIrreducible_of_connected U.separates Q.connected hi
    let T : LieSubmodule ℂ Q.levi X.V := { N with lie_mem := fun {x v} hv ↦ hn x v hv }
    exact (IsSimpleOrder.eq_bot_or_eq_top T).imp
      (congrArg LieSubmodule.toSubmodule) (congrArg LieSubmodule.toSubmodule)
  obtain ⟨Z,hZ,f,hf,he⟩ := h hd Q 0 X.action hs ha hχ
  have hm (x : Q.levi) (v : Z.V) : f (Z.action x v) = X.action x (f v) := by
    simpa only [Complex.ofReal_zero,neg_zero,zero_mul,zero_smul,add_zero] using he x v
  have hi' := Representations.intertwines_of_lie Q.connected Z X f hm
  exact ⟨Z,ofMap f hi',X.lie_surjective_of_simple U.separates Q.connected hi Z.action f hf hm,hZ⟩

end ClassicalFPP.UnitaryMatrixCoordinates.BlockInductionCoordinates
