import SharedGK.Modules.Basic
import AlgebraicFPP.InductionStageDetection
import AlgebraicFPP.RelativeReturnEvaluation

/-! A relative coefficient simultaneously detecting all scalar endomorphisms. -/
noncomputable section
open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups WithConv
open scoped TensorProduct Classical
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4600
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open Representations RationalComodule RationalInduction
namespace InductionStage
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [R : P.Presentation]
  [FiniteDimensional ℂ g] (Q : InductionStage P B)

local notation "hC" => R.separates
local notation "hB" => Q.ambientPresentation.separates
local notation "K" => P.tangentImagePair R.separates R.conjugate_inclusion
local notation "r" => Q.compact
local notation "M" => Q.restrictedCompactPair
local notation "s" => Q.compactLieRestriction
local notation "hK" => (P.tangentImagePresentation R.separates R.conjugate_inclusion).preservesBracket
local notation "hM" => Q.restrictedCompactPresentation.preservesBracket
local notation "hp" => P.tangentImagePair_adjoint hC R.conjugate_inclusion
local notation "hq" => P.tangentImagePair_restrict_adjoint hC R.conjugate_inclusion Q.compact
local notation "ip" => P.tangentImagePair_inclusion hC R.conjugate_inclusion
local notation "iq" => P.tangentImagePair_restrict_inclusion hC R.conjugate_inclusion Q.compact
local notation "dp" => R.adjoint_differential
local notation "dq" => Q.ambientPresentation.adjoint_differential
local notation "ResK" => P.compactRestrictionFunctor
local notation "ResM" => Q.restrictAmbientToCompact
local notation "H" => (M).tangentImage
local notation "L" => (M).tangentImagePair hB Q.restrictedCompactPresentation.conjugate_inclusion
local notation "hi" => (M).tangentImagePair_adjoint hB Q.restrictedCompactPresentation.conjugate_inclusion
local notation "hinc" => (M).tangentImagePair_inclusion hB Q.restrictedCompactPresentation.conjugate_inclusion
local notation "hder" => Q.restrictedCompactPresentation.adjoint_differential
local notation "hL" => (M).inclusion.surjective_rangeRestrict
local notation "Co" => LieCochain.relativePairCoefficientCochainFunctor
  (H) (M) (L) (hM) (hi) hB (hinc) (hder) (hL)
local notation:max "CoH" n:arg => (Co) ⋙
  HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n
local notation:max "Gᵀ" T:arg => tensorRight (finiteDualModule hB (restrictCompact s T)) hB

attribute [local instance] finiteDimensional_restrictCompact finiteDimensional_restrictCompactFunctor_obj

local notation:max "Eᶜ" n:arg => ⋀[ℂ]^n Q.compactDirections
local notation:max "Bᶜ" T:arg => corestrictRationalComodule Q.compact.coordinate.toCoalgHom (T).coaction

/-- The class of a compact multiplicity vector and a representative
with the same scalar returns. The intermediate complex is unrestricted. -/
def ScalarRepresentative (X : Representations.{0} Q.ambientPair) (n : ℕ)
    (T : Representations.{0} K) [FiniteDimensional ℂ T.V]
    (f : T ⟶ (ResK).obj ((Q.derived n).obj X))
    (z : (Q.compactCoefficientComplex T X).X n) : Prop :=
  let S := Q.compactCoefficientComplex T X
  let x := (Q.compactHomIso T X n).hom f
  ∀ {N : CochainComplex (ModuleCat.{0} ℂ) ℕ} (l : S ⟶ N) (k : N ⟶ S) (c : ℂ),
    HomologicalComplex.homologyMap k n (HomologicalComplex.homologyMap l n x) = c • x →
      k.f n (l.f n z) = c • z

theorem scalar_representative (X : Representations.{0} Q.ambientPair) (n : ℕ)
    (T : Representations.{0} K) [FiniteDimensional ℂ T.V]
    (hprev : ∀ i, i + 1 = n →
      letI := Q.exteriorCompact i
      letI := Bᶜ T
      letI := tensor ℂ B (Eᶜ i) T.V
      letI := X.coaction
      ∀ z : Hom ℂ B ((Eᶜ i) ⊗[ℂ] T.V) X.V, z = 0)
    (f : T ⟶ (ResK).obj ((Q.derived n).obj X)) (hf : f ≠ 0) :
    letI := Q.exteriorCompact n
    letI := Bᶜ T
    letI := tensor ℂ B (Eᶜ n) T.V
    letI := X.coaction
    ∃ z : (Q.compactCoefficientComplex T X).X n, Q.compactCochainEquiv T X n z ≠ 0 ∧
      Q.ScalarRepresentative X n T f z := by
  have h₀ (i : ℕ) (hi₀ : i + 1 = n) (z : (Q.compactCoefficientComplex T X).X i) : z = 0 := by
    apply (Q.compactCochainEquiv T X i).injective
    exact (hprev i hi₀ _).trans (map_zero _).symm
  let c := Q.compactHomIso T X n
  have hx : c.hom f ≠ 0 :=
    fun h ↦ hf (c.toLinearEquiv.injective (h.trans (map_zero c.toLinearEquiv).symm))
  obtain ⟨z,hz,he⟩ := @LieCochain.cochain_scalar_of_class
    (Q.compactCoefficientComplex T X) n h₀ (c.hom f) hx
  exact ⟨z,fun h ↦ hz ((Q.compactCochainEquiv T X n).injective
    (h.trans (map_zero _).symm)),he⟩

end InductionStage

end ClassicalFPP
