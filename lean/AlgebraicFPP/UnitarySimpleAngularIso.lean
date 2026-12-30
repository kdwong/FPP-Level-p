import AlgebraicFPP.UnitarySelectedAngular
import AlgebraicFPP.CoverLieEquivalence
import SharedGK.Subquotients.Subobjects

/-! Uniqueness of the simple angular constituent of a unitary Levi. -/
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

variable {X Y Z W : Representations.{0} Q.leviPair}

theorem translated_zero (X : Representations.{0} Q.leviPair) :
    Q.translated 0 X = X.action := by
  apply LieHom.ext
  intro x
  apply LinearMap.ext
  intro v
  exact (Q.translated_apply 0 X x v).trans (by simp)

/-- Two simple constituents of the prescribed principal series
carrying the same angular character are isomorphic. The two ambient
principal series may be different realizations. -/
theorem simple_angular_iso (hZ : Q.IsPrincipalSeries Z) (hW : Q.IsPrincipalSeries W)
    (hx : X.IsIrreducible) (hy : Y.IsIrreducible)
    (hX : Representations.IsSubquotient X Z) (hY : Representations.IsSubquotient Y W)
    (ha : Q.HasAngularLine 0 X.action) (hb : Q.HasAngularLine 0 Y.action) :
    Nonempty (X ≅ Y) := by
  have χ (S T : Representations.{0} Q.leviPair) (h : Q.IsPrincipalSeries T)
      (hs : Representations.IsSubquotient S T) : Q.HasBlockCharacter 0 (Q.translated 0 S) := by
    obtain ⟨U,i,q,hi,hq⟩ := hs
    exact Q.principal_subquotient_character 0 T S h
      ⟨U,i,q,GK.mono_of_injective i hi,GK.epi_of_surjective q hq⟩
  rw [← Q.translated_zero X] at ha
  rw [← Q.translated_zero Y] at hb
  obtain ⟨e,he⟩ := Q.angular_equiv (χ X Z hZ hX) (χ Y W hW hY) ha hb
    (simple_shifted_of_connected (Z := X) Q.connected hx (Q.leviShift 0))
    (simple_shifted_of_connected (Z := Y) Q.connected hy (Q.leviShift 0))
  rw [Q.translated_zero,Q.translated_zero] at he
  let U := Q.leviPairPresentation
  letI := U.pair.finite
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) :=
    FiniteDimensional.of_injective Q.leviPair.inclusion.toLinearMap U.injective
  exact ⟨isoOfLinearEquiv e (intertwines_of_lie Q.connected X Y e.toLinearMap he)⟩

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
