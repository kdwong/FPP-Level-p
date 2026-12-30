import AlgebraicFPP.CompactRestrictionQuotient
import ClassicalFPP.SectionFourLemma47Reciprocity
import ClassicalFPP.SectionFourLemma47CompactKernel

/-! Surjectivity of evaluation at a split flag. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 400000
set_option maxRecDepth 3000

namespace ClassicalFPP.SectionFour
open OrdinaryInduction
attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification


variable {n : ℕ}
local notation "Ax" => Fin n ⊕ Fin n
local notation "w" => splitDiagonalWeights (R := ℝ) («I» := Fin n)
local notation:max "B" a:arg => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a)
local notation:max "res" a:arg => lemma47SplitCompactComplexRestriction a
local notation:max "l" a:arg => lemma47OriginalSplitLeviLie n a
local notation:max "par" a:arg => lemma47OriginalSplitParabolicLie n a
local notation:max "L" a:arg => lemma47SplitLeviPair a
local notation "P₀" => originalSymplecticCartanPair n

local notation "A₀" => (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n)
local notation "E" => symplecticComplexification (I := Fin n)
local notation "P" => (originalSymplecticCartanPair n).pairCoordinates

open TauCeti.Comodule

private theorem surj_from_compact_hom
    {A J g₁ g₂ : Type} [CommRing A] [CommRing J] [HopfAlgebra ℂ A] [HopfAlgebra ℂ J]
    [LieRing g₁] [LieAlgebra ℂ g₁] [LieRing g₂] [LieAlgebra ℂ g₂]
    {Q : GKCoordinates A g₁} [Q.Presentation] {Q' : GKCoordinates J g₂} [Q'.Presentation] (N : NormalizedData Q Q')
    (hP : EnvelopingCoaction.PreservesBracket Q.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} Q')
    (hs : ∀ (k : ℕ) (σ : TauCeti.Comodule ℂ A (Fin k → ℂ)),
      Function.Surjective (N.parameterEvaluationCompactHom hP χ Z σ))
    (h : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : TauCeti.Comodule ℂ J V) (v : V),
      ∃ (k : ℕ) (σ : TauCeti.Comodule ℂ A (Fin k → ℂ)),
        letI := σ
        letI : TauCeti.Comodule ℂ J (Fin k → ℂ) :=
          Corestrict N.parabolicData.compact.coordinate.toCoalgHom
        letI := ρ
        ∃ (f : Hom ℂ J (Fin k → ℂ) V) (z : Fin k → ℂ), f z = v) :
    Function.Surjective (N.parameterEvaluation hP χ Z) := by
  let W := pairCharacterTwist χ (N.inflationFunctor.obj Z)
  intro v
  obtain ⟨k, σ, f, z, hz⟩ := h W.coaction v
  let := σ
  let := ((N.parameterFunctor χ hP).obj Z).coaction
  let : TauCeti.Comodule ℂ J (Fin k → ℂ) :=
    Corestrict N.parabolicData.compact.coordinate.toCoalgHom
  let := W.coaction
  obtain ⟨F, hF⟩ := hs k σ f
  exact ⟨F z, (DFunLike.congr_fun hF z).trans hz⟩

set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation


/-- The quotient form of the embedding theorem for a reductive
subgroup in characteristic zero. Here the compact complexification
is GL(n) and the closed subgroup preserving a signed split flag is
GL on the zero block times O on each pair of nonzero blocks.
All components of the orthogonal groups are included.

I. V. Arzhantsev, *Invariant ideals and Matsushima's criterion*,
Proposition 2.2 and Lemma 2.5(3), pp. 2–3.
Apply the embedding assertion to the dual of a finite-dimensional
submodule containing the specified vector, dualize and compose with
its inclusion. The coordinate surjection records closedness.
https://arxiv.org/pdf/math/0506430 -/
theorem split_compact_restriction_quotient (d : Fin n → ℝ)
    (hs : Function.Surjective (res d))
    {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : TauCeti.Comodule ℂ (B d) V) (v : V) :
    ∃ (k : ℕ) (σ : TauCeti.Comodule ℂ A₀ (Fin k → ℂ)),
      letI := σ
      letI : TauCeti.Comodule ℂ (B d) (Fin k → ℂ) :=
        Corestrict (lemma47SplitCompactComplexRestriction d).toCoalgHom
      letI := ρ
      ∃ (f : Hom ℂ (B d) (Fin k → ℂ) V) (z : Fin k → ℂ), f z = v :=
  exists_finite_restriction_preimage (lemma47SplitCompactComplexRestriction d).toCoalgHom hs
    (lemma47SplitAmbientPresentation d).separates (lemma47SplitCompact_reductive d) ρ v

/-- Frobenius reciprocity lifts the compact map, so evaluation
on the actual normalized induction reaches every inducing vector. -/
theorem split_parameterEvaluation_surjective (d : Fin n → ℝ)
    (χ : PairCharacter (lemma47SplitNormalizedData d).parabolicData.parabolicPair)
    (Z : Representations.{0} (L d)) :
    Function.Surjective ((lemma47SplitNormalizedData d).parameterEvaluation
      (P₀).preservesBracket χ Z) :=
  surj_from_compact_hom (lemma47SplitNormalizedData d) (P₀).preservesBracket χ Z
    (fun _ σ ↦ (lemma47SplitParameterEvaluation_bijective d χ Z σ).2)
    (fun ρ v ↦ split_compact_restriction_quotient d (lemma47SplitCompactComplexRestriction_surjective d) ρ v)

end ClassicalFPP.SectionFour
