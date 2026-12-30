import ClassicalFPP.SectionFourZeroSignWallEvaluation

/-! Injectivity of the rank-one factor on the detecting types. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option quotPrecheck false
set_option autoImplicit false
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

set_option maxHeartbeats 620000

private theorem wallParity_cases (k : ℕ) (hk : k < 2) : (k : ℤ) = 0 ∨ (k : ℤ) = 1 := by
  omega

/-- Injectivity of the operator on a given compact multiplicity space
under the normalization on the weight space of weight $b$. -/
abbrev WallMultiplicityInjective
    {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates A g} [P.Presentation] (X : Representations.{0} P)
    {W : Type} [AddCommGroup W] [Module ℂ W] (ε : X.V →ₗ[ℂ] W)
    (j : RealPlane.planeLie →ₗ⁅ℂ⁆ g) (b : ℤ)
    {V : Type} [AddCommGroup V] [Module ℂ V] (c : TauCeti.Comodule ℂ A V) : Prop :=
    ∀ {Y : Representations.{0} P} (F : X ⟶ Y) (ε' : Y.V →ₗ[ℂ] W),
      (∀ x ∈ (X.action (j RealPlane.planeH)).eigenspace (b : ℂ),
        ε' (Representations.linearMap F x) = ε x) →
      letI := c
      letI := X.coaction
      ∀ G G' : TauCeti.Comodule.Hom ℂ A V X.V,
        (∀ v, Representations.linearMap F (G v) = Representations.linearMap F (G' v)) → G = G'

abbrev WallCircleCriterion
    {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates A g} [P.Presentation] (X : Representations.{0} P)
    {W : Type} [AddCommGroup W] [Module ℂ W] (ε : X.V →ₗ[ℂ] W)
    (j : RealPlane.planeLie →ₗ⁅ℂ⁆ g) (d : AlgebraicGroupLieAlgebra ℂ A)
    (b : ℤ)
    {V : Type} [AddCommGroup V] [Module ℂ V] (c : TauCeti.Comodule ℂ A V)
    (point : ℂˣ → (A →ₐ[ℂ] ℂ)) : Prop :=
    let E : Module.End ℂ V := letI := c; coactComponent (tangentFunctional A d) (M := V)
    P.inclusion d = j RealPlane.planeH →
    (⨆ k : ℤ, ⨆ _ : -2 ≤ k ∧ k ≤ 2, E.eigenspace (k : ℂ)) = ⊤ →
    (∀ (k : ℤ) (v : V), v ∈ E.eigenspace (k : ℂ) → ∀ z : ℂˣ,
      atPoint (point z) c v = ((z : ℂ) ^ k) • v) →
    WallMultiplicityInjective X ε j b c

/-- On each circle character, inducing evaluation detects the image
of a compact map and the opposite parity contributes zero. Apply the
rank-one criterion with the coefficient space still arbitrary. -/
private theorem rankOne_of_circleEvaluation
    {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates A g} [P.Presentation] (X : Representations.{0} P)
    {W : Type} [AddCommGroup W] [Module ℂ W] (ε : X.V →ₗ[ℂ] W)
    (j : RealPlane.planeLie →ₗ⁅ℂ⁆ g) (d : AlgebraicGroupLieAlgebra ℂ A)
    (b : ℤ) (hb : b = 0 ∨ b = 1) (u : ℝ) (hu : 1 < u) {s : ℂ} (hs : s = (u : ℂ))
    {V : Type} [AddCommGroup V] [Module ℂ V] (c : TauCeti.Comodule ℂ A V)
    (point : ℂˣ → (A →ₐ[ℂ] ℂ))
    (hsource : ∀ Y : RealPlane.planeLie, Y.val 1 0 = 0 →
      ε.comp (X.action (j Y)) = ((s + 1) * Y.val 0 0) • ε)
    (hweight : ∀ (k : ℤ) (v : V), (∀ z : ℂˣ, atPoint (point z) c v = ((z : ℂ) ^ k) • v) →
      letI := c
      letI := X.coaction
      ∀ G : TauCeti.Comodule.Hom ℂ A V X.V,
        (ε (G v) = 0 → G v = 0) ∧ (k % 2 ≠ b → G v = 0)) :
    WallCircleCriterion X ε j d b c point := by
  subst s
  refine fun hd hspan hcharacters {Y} F ε' hnorm ↦ ?_
  refine signRankOne_compactMultiplicity_injective_of_sourceEvaluation
    F j d hd b hb u hu ε ε' hsource c hspan ?_ ?_ ?_
  · exact fun G k v hv ↦ (hweight k v (hcharacters k v hv) G).1
  · exact fun G k hk v hv ↦ (hweight k v (hcharacters k v hv) G).2 hk
  · intro x hx
    apply hnorm x
    simpa only [mul_zero, add_zero] using hx

/-- Transport the pointwise degree bound along the coordinate equality
before specializing the circle to the wall. -/
private theorem circleWeights_of_pointTwo
    {A V : Type} [CommRing A] [HopfAlgebra ℂ A] [AddCommGroup V] [Module ℂ V]
    (φ : A →ₐc[ℂ] DiagonalLaurentCoordinate (Fin 1)) (c : TauCeti.Comodule ℂ A V)
    (point : ℂˣ → (A →ₐ[ℂ] ℂ))
    (he : ∀ z, (diagonalLaurentEvaluation 1 (fun _ ↦ z)).comp φ.toAlgHom = point z)
    (hb : ∀ (k : ℤ) (v : V), v ≠ 0 →
      atPoint (point (Units.mk0 2 (by norm_num))) c v =
        ((2 : ℂ) ^ k) • v → -2 ≤ k ∧ k ≤ 2) :
    let d := coordinateTangentMap φ (diagonalLaurentTangent (0 : Fin 1))
    let E : Module.End ℂ V := letI := c; coactComponent (tangentFunctional A d) (M := V)
    (⨆ k : ℤ, ⨆ _ : -2 ≤ k ∧ k ≤ 2, E.eigenspace (k : ℂ)) = ⊤ ∧
      ∀ (k : ℤ) (v : V), v ∈ E.eigenspace (k : ℂ) → ∀ z : ℂˣ,
        atPoint (point z) c v = ((z : ℂ) ^ k) • v := by
  have hpoint : (fun z : ℂˣ ↦ (diagonalLaurentEvaluation 1 (fun _ ↦ z)).comp φ.toAlgHom) = point :=
    funext he
  subst point
  exact algebraicCircle_boundedWeights φ c (-2) 2 hb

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

variable (h : ∀ i j : Fin n ⊕ Fin n, w c i < w c j → w a i < w a j)

include h in
/-- Apply the rank-one source calculation to the actual wall
induction. Only the compact degree bound on the restricted test
representation, its circle characters, and the normalization on the
source normalizing line enter the compact calculation. -/
theorem zeroSignFlagStage_rankOneFactor_injective {p q : Idx}
    (hpq : w a p < w a q) (hc : w c p = w c q)
    (hs : ∀ u v : Idx, u ≠ v → w c u = w c v →
      ∀ k : Fin n, (k = Sum.elim id id p ∨ k = Sum.elim id id q) ↔
        (k = Sum.elim id id u ∨ k = Sum.elim id id v))
    (ν : Module.Dual ℂ (Fin n → ℂ)) (U : Finset (Fin n)) (u : ℝ) (hu : 1 < u)
    (huν : zeroSignWallCorootParameter p q ν = (u : ℂ))
    {V : Type} [AddCommGroup V] [Module ℂ V] (dV : TauCeti.Comodule ℂ C V)
    (tangent : AlgebraicGroupLieAlgebra ℂ C) :
    let Z := centralSubsetSignModule U
    let ξ := zeroSignFlagStageInnerCharacter a c f hf ha ν
    let hQ := zeroPrincipalStage_levi_preservesBracket c
    let X := ((M).parameterFunctor ξ hQ).obj Z
    let ε := (M).parameterEvaluation hQ ξ Z
    let hn : p ≠ q := fun h ↦ (ne_of_lt hpq) (congrArg (w a) h)
    let rankOne := zeroSignFlagWallRankOneLieHom c hc hn
    let b : ℤ := zeroSignWallParity U p q
    WallCircleCriterion («A» := C) («g» := ↥(L)) («P» := Q) X (W := Z.V)
      ε rankOne tangent b dV (zeroSignWallCirclePoint c hc hn) := by
  intro Z ξ hQ X ε hn rankOne b
  have hb := wallParity_cases _ (zeroSignWallParity_lt_two U p q)
  have hsource := zeroSignFlagStageInner_upperTriangular_evaluation a c f hf ha
    (p := p) (q := q) hpq hc hs ν Z hn
  have hweight := zeroSignFlagStage_compactMap_circleWeight a c f hf ha h
    (p := p) (q := q) hpq hc hs ν U dV
  unfold zeroSignWallCorootParameter at huν
  refine rankOne_of_circleEvaluation («P» := Q) («A» := C) («g» := ↥(L)) X (W := Z.V) ε rankOne tangent b hb u hu huν
    dV (zeroSignWallCirclePoint c hc hn) hsource ?_
  intro k v hv
  exact hweight k v hv

include h in
/-- At an actual complementary wall the bound can be checked at one
point of the original circle. The same Laurent coordinate morphism
supplies the infinitesimal action and all circle characters. -/
theorem zeroSignFlagStage_rankOneFactor_injective_of_pointTwo {p q : Idx}
    (hpq : w a p < w a q) (hc : w c p = w c q)
    (hs : ∀ u v : Idx, u ≠ v → w c u = w c v →
      ∀ k : Fin n, (k = Sum.elim id id p ∨ k = Sum.elim id id q) ↔
        (k = Sum.elim id id u ∨ k = Sum.elim id id v))
    (ν : Module.Dual ℂ (Fin n → ℂ)) (U : Finset (Fin n)) (u : ℝ) (hu : 1 < u)
    (huν : zeroSignWallCorootParameter p q ν = (u : ℂ))
    {V : Type} [AddCommGroup V] [Module ℂ V] (dV : TauCeti.Comodule ℂ C V) :
    let Z := centralSubsetSignModule U
    let ξ := zeroSignFlagStageInnerCharacter a c f hf ha ν
    let hQ := zeroPrincipalStage_levi_preservesBracket c
    let X := ((M).parameterFunctor ξ hQ).obj Z
    let ε := (M).parameterEvaluation hQ ξ Z
    let hn : p ≠ q := fun h ↦ (ne_of_lt hpq) (congrArg (w a) h)
    let rankOne := zeroSignFlagWallRankOneLieHom c hc hn
    let b : ℤ := zeroSignWallParity U p q
    (∀ (k : ℤ) (v : V), v ≠ 0 →
      atPoint (zeroSignWallCirclePoint c hc hn (Units.mk0 2 (by norm_num))) dV v =
        ((2 : ℂ) ^ k) • v → -2 ≤ k ∧ k ≤ 2) →
    WallMultiplicityInjective («A» := C) («g» := ↥(L)) («P» := Q) X (W := Z.V)
      ε rankOne b dV := by
  intro Z ξ hQ X ε hn rankOne b hbound
  let φ := zeroSignWallCircleCoordinate c hc hn
  let d := coordinateTangentMap φ (diagonalLaurentTangent (0 : Fin 1))
  have hw := circleWeights_of_pointTwo φ dV (zeroSignWallCirclePoint c hc hn)
    (zeroSignWallCircleCoordinate_evaluation c hc hn) hbound
  have ht := zeroSignFlagStage_rankOneFactor_injective a c f hf ha h
    (p := p) (q := q) hpq hc hs ν U u hu huν dV d
  intro Y
  exact ht (zeroSignWallCircleCoordinate_tangent c hc hn) hw.1 hw.2 (Y := Y)

end Nested

end ClassicalFPP.SectionFour
