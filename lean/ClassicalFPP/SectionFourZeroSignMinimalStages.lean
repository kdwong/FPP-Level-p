import ClassicalFPP.SectionFourZeroSignFlagEvaluation
import ClassicalFPP.SectionFourZeroSignWallWeights

/-! Injectivity on the compact multiplicities after outer induction. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option quotPrecheck false
set_option autoImplicit false
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {n : ℕ} (a c : Fin n → ℝ)

local notation "P" => originalSymplecticCartanPair n
local notation "A" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n
local notation "B" => ZeroSignCoordinateAlgebra n
local notation "C" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate c
local notation "T" => zeroSignCartanPair n
local notation "D" => lemma47OriginalSplitParabolicLie n a
local notation "D'" => lemma47OriginalSplitParabolicLie n c
local notation "L" => lemma47OriginalSplitLeviLie n c
local notation "Q" => lemma47SplitLeviPair c
local notation "S" => (D).comap (L).incl
local notation "r" => lemma47SplitCompactComplexRestriction c
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

private local instance : Module.Free ℂ B := Module.Free.of_divisionRing ..
private local instance : Module.Flat ℂ B := Module.Flat.of_free
private local instance : Module.Free ℂ C := Module.Free.of_divisionRing ..
private local instance : Module.Flat ℂ C := Module.Flat.of_free

variable (f : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate c) →ₐc[ℂ] ZeroSignCoordinateAlgebra n)
  (hf : f.comp (lemma47SplitCompactComplexRestriction c) = zeroSignRestriction n)
variable (ha : Function.Injective (w a))

local notation "N" => zeroSignFlagNormalizedData a
local notation "O" => lemma47SplitNormalizedData c
local notation "M" => zeroSignStageNormalizedData c f hf (D) (zeroSignFlag_stable a)

local notation "Idx" => Fin n ⊕ Fin n

section Nested

set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

variable (h : ∀ i j : Fin n ⊕ Fin n, w c i < w c j → w a i < w a j)

include h in
/-- The normalized factor lifted from the actual wall acts injectively
on the ambient detecting multiplicity. The evaluation identity is the
rank-one restriction of Knapp--Stein II, Proposition 7.5. -/
theorem zeroSignFlagStage_outerFactor_injective {p q : Idx}
    (hpq : w a p < w a q) (hc : w c p = w c q)
    (hs : ∀ i j : Idx, i ≠ j → w c i = w c j →
      ∀ axis : Fin n, (axis = Sum.elim id id p ∨ axis = Sum.elim id id q) ↔
        (axis = Sum.elim id id i ∨ axis = Sum.elim id id j))
    (ν : Module.Dual ℂ (Fin n → ℂ)) (U : Finset (Fin n)) (exponent : ℝ) (hu : 1 < exponent)
    (huν : zeroSignWallCorootParameter p q ν = (exponent : ℂ))
    (τ : CompactType (compactSymplecticCoordinateAlgebra n)) :
    let Z := centralSubsetSignModule U
    let ξ := zeroSignFlagStageInnerCharacter a c f hf ha ν
    let hQ := zeroPrincipalStage_levi_preservesBracket c
    let X := ((M).parameterFunctor ξ hQ).obj Z
    let ε := (M).parameterEvaluation hQ ξ Z
    let hn : p ≠ q := fun h ↦ (ne_of_lt hpq) (congrArg (w a) h)
    let rankOne := zeroSignFlagWallRankOneLieHom c hc hn
    let parity : ℤ := zeroSignWallParity U p q
    let dτ := corestrictRationalComodule (r).toCoalgHom τ.action
    let χ := zeroSignFlagStageOuterCharacter c
    let G := (O).parameterFunctor χ (P).preservesBracket
    (∀ (weight : ℤ) (v : Fin τ.dim → ℂ), v ≠ 0 →
      atPoint (zeroSignWallCirclePoint c hc hn (Units.mk0 2 (by norm_num))) dτ v =
         ((2 : ℂ) ^ weight) • v → -2 ≤ weight ∧ weight ≤ 2) →
    ∀ {Y : Representations.{0} Q} (F : X ⟶ Y) (ε' : Y.V →ₗ[ℂ] ℂ),
      (∀ x ∈ (X.action (rankOne RealPlane.planeH)).eigenspace (parity : ℂ),
        ε' (Representations.linearMap F x) = ε x) →
    ∀ {X' Y' : Representations.{0} (P).pairCoordinates}
      (eX : X' ≅ G.obj X) (eY : Y' ≅ G.obj Y) (A₁ : X' ⟶ Y'),
      (O).parameterEvaluation (P).preservesBracket χ Y ∘ₗ Representations.linearMap (A₁ ≫ eY.hom) =
        Representations.linearMap F ∘ₗ ((O).parameterEvaluation (P).preservesBracket χ X ∘ₗ
          Representations.linearMap eX.hom) →
      Function.Injective (Representations.compactMultiplicityMap («A» := A) («P» := (P).pairCoordinates)
        (MonoidHom.id (WithConv (A →ₐ[ℂ] ℂ))) (pointRepresentation («B» := A) τ.action) A₁) := by
  intro Z ξ hQ X ε hn rankOne parity dτ χ G hbound Y F ε' hnorm X' Y' eX eY A₁ hA₁
  have hin := zeroSignFlagStage_rankOneFactor_injective_of_pointTwo a c f hf ha h
     hpq hc hs ν U exponent hu huν dτ hbound F ε' hnorm
  have hpost := (O).parameterEvaluation_staged_multiplicity_injective (P).preservesBracket χ X
    (lemma47_original_parabolic_compact_tangent_span n c) rfl eX eY F A₁ hA₁ τ.action hin
  let E := pointHomEquiv (compactCoordinateAlgebraicPointsSeparate n) τ.action X'.coaction
  intro ϕ ψ heq
  apply E.symm.injective
  apply hpost
  intro v
  exact DFunLike.congr_fun heq v

end Nested

end ClassicalFPP.SectionFour
