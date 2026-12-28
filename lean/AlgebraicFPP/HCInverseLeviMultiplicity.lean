import ClassicalFPP.RightInductionRationalInvariantMultiplicity
import ClassicalFPP.SelectedBottomLayerRealization
import AlgebraicFPP.HCForms
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCSelectedBottomLayerRealization

noncomputable section

set_option maxHeartbeats 800000

open CategoryTheory TauCeti.Comodule ClassicalFPP.Representations ClassicalFPP.RationalComodule
open Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

universe u

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q) (X : Langlands.HarishChandra.HC.{u} ρX.pair)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "K" => fixedEnvelopingSubalgebra P.adjoint P.preservesBracket
local notation "J" => fixedEnvelopingSubalgebra Q.leviPair.adjoint Q.levi_preservesBracket
local notation "H" => Q.nilradicalCohomology C.leviPoints (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) Q.noncompactRadicalDegree

variable (δ : CompactType A₀) (τ : LeviCompactType B)
variable (hX : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible) (μ lambdaA ξ : C.Weight)
  (hlow : D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction δ) (hδ : D.IsHighestWeight δ μ)
  («hλ» : C.IsLambdaA μ lambdaA) (hcontains : C.ContainsLambdaAParabolic lambdaA)
  (hτ : C.IsLeviHighestWeight τ ξ) (hshift : μ = ξ + C.noncompactShift)

local notation:max "M" Y:arg => @Hom ℂ B (Fin τ.dim → ℂ) (Langlands.HarishChandra.GK.V Y) _ _ _ _ _ _
  τ.action _ _ (Representations.coaction Y)
local notation:max "N" Y:arg => @Hom ℂ A (Fin δ.dim → ℂ) (Langlands.HarishChandra.GK.V Y) _ _ _ _ _ _
  δ.action _ _ (Representations.coaction Y)
local notation "π" => Q.cohomologicalFixedEnvelopingProjection C.ambientPoints
  C.leviPoints C.leviConnected
local notation:max "F" Y:arg => fixedEnveloping_compactHomEnd τ.action Q.levi_preservesBracket C.leviPoints Y
local notation:max "G" Y:arg => fixedEnveloping_compactHomEnd δ.action P.preservesBracket C.ambientPoints Y

include hX hlow hδ «hλ» hcontains hτ hshift

/-- A Levi subquotient of the prescribed nilradical cohomology and a
second inducing module for the same ambient irreducible have compact
multiplicity vectors with nested annihilators under the relative
projection. The vector in the nilradical subquotient can be prescribed. -/
theorem exists_relativeAnnihilator_inclusion_of_selectedSubquotient_hc
    [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (Z L : Representations.{u} Q.leviPair)
    (hsub : Representations.IsSubquotient Z (H)) (hocc : τ.Occurs Z.coaction)
    (S : ABPTV.BottomLayerSubquotient Q L X)
    (hscalar : ∀ x, (Q.normalizedLevi L).action Q.gradingInLevi x =
      (ξ C.compactGrading + Q.determinantTrace Q.gradingInLevi) • x)
    (f : M Z) (hf : f ≠ 0) :
    ∃ k : M L, k ≠ 0 ∧ ∀ a : K, F L (π a) k = 0 → F Z (π a) f = 0 := by
  letI := Eₐ.decidable
  letI := Eₗ.decidable
  letI := δ.action
  letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
  letI := τ.action
  letI := Z.coaction
  letI := L.coaction
  letI := S.source.coaction
  let I := Q.rightCohomologicalInduction Q.degree L
  letI := I.coaction
  letI := (H).coaction
  have hleviData := C.exists_prescribedLeviMultiplicityEquiv_of_nilradicalSubquotient_hc
    X Eₐ C.ambient_isLinearlyReductive C.levi_isLinearlyReductive C.leviConnected hX
    δ μ lambdaA hlow hδ «hλ» hcontains Z hsub τ ξ hτ hshift hocc
  obtain ⟨e, F₀, he, hF₀⟩ := hleviData
  let e₀ : N (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) ≃ₗ[ℂ] M Z := e.trans F₀
  have he₀ (a : K) (j : N (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X)) :
      e₀ (G (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) a j) = F Z (π a) (e₀ j) :=
    (congrArg F₀ (he a j)).trans (hF₀ (π a) (e j))
  have hinducedData := C.exists_ambientMultiplicityEquiv_leviMultiplicity_fixedEnveloping_of_grading
    C.leviConnected Eₐ.summand Eₐ.internal Eₐ.finite Eₗ.summand Eₗ.internal Eₗ.finite
    Eₐ.trivial Eₐ.trivial_eq Eₗ.trivial Eₗ.trivial_eq L δ τ ξ (hshift ▸ hδ) hτ hscalar
  obtain ⟨e₁, he₁⟩ := hinducedData
  let i := postcompose (U := Fin δ.dim → ℂ) (toComoduleHom (morphism_intertwines S.inclusion))
  let q := postcompose (U := Fin δ.dim → ℂ) (toComoduleHom (morphism_intertwines S.quotient))
  have hi : Function.Injective i := postcompose_injective _ S.injective
  have hq : Function.Surjective q :=
    postcompose_surjective C.ambient_isLinearlyReductive _ S.surjective
  obtain ⟨j, hj⟩ := hq (e₀.symm f)
  have heq : e₀ (q j) = f := (congrArg e₀ hj).trans (e₀.apply_symm_apply f)
  let j₁ := e₁.toLinearMap.comp i
  have hj₁ : Function.Injective j₁ := e₁.injective.comp hi
  let k : M L := j₁ j
  have hk : k ≠ 0 := by
    intro hz
    have hj₀ : j = 0 := hj₁ (hz.trans j₁.map_zero.symm)
    exact hf (heq.symm.trans ((congrArg (e₀.toLinearMap.comp q) hj₀).trans
      (e₀.toLinearMap.comp q).map_zero))
  refine ⟨k, hk, fun a ha ↦ ?_⟩
  have hi' (w : N S.source) : i (G S.source a w) = G I a (i w) :=
    fixedEnveloping_compactHomEnd_postcompose δ.action P.preservesBracket
      C.ambientPoints S.inclusion a w
  have hq' (w : N S.source) : q (G S.source a w) = G (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) a (q w) :=
    fixedEnveloping_compactHomEnd_postcompose δ.action P.preservesBracket
      C.ambientPoints S.quotient a w
  have hzero : G S.source a j = 0 :=
    hj₁ (((congrArg e₁ (hi' j)).trans ((he₁ a (i j)).trans ha)).trans j₁.map_zero.symm)
  exact (congrArg (F Z (π a)) heq.symm).trans ((he₀ a (q j)).symm.trans
    ((congrArg e₀ (hq' j).symm).trans ((congrArg (e₀.toLinearMap.comp q) hzero).trans
      (e₀.toLinearMap.comp q).map_zero)))

/-- If the inducing modules are distinct, any nonzero vector in the
prescribed Levi multiplicity has a companion in the competing module
for which a separating Levi operator admits no lift on those two
vectors through the relative projection. -/
theorem exists_nonliftable_relativeOperator_of_distinct_selected_hc
    [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (Z L : Representations.{u} Q.leviPair)
    (hZ : Z.IsIrreducible) (hL : L.IsIrreducible) (hne : ¬ Nonempty (Z ≅ L))
    (hsub : Representations.IsSubquotient Z (H)) (hocc : τ.Occurs Z.coaction)
    (S : ABPTV.BottomLayerSubquotient Q L X)
    (hscalar : ∀ x, (Q.normalizedLevi L).action Q.gradingInLevi x =
      (ξ C.compactGrading + Q.determinantTrace Q.gradingInLevi) • x)
    (f : M Z) (hf : f ≠ 0) :
    ∃ (k : M L), k ≠ 0 ∧ ∃ b : J,
      F Z b f = f ∧ F L b k = 0 ∧
      ¬ ∃ a : K, F Z (π a) f = F Z b f ∧ F L (π a) k = F L b k := by
  have hcontainData := C.exists_relativeAnnihilator_inclusion_of_selectedSubquotient_hc X
    δ τ hX μ lambdaA ξ hlow hδ «hλ» hcontains hτ hshift Eₐ Eₗ Z L hsub hocc S hscalar f hf
  obtain ⟨k, hk, hAnn⟩ := hcontainData
  have hdistinctData := Z.exists_fixed_enveloping_distinguishing_pair_modules τ.action
    Q.levi_preservesBracket Eₗ C.leviPoints C.leviConnected hZ hL hne f k
  obtain ⟨b₀, hb₀, hbZ, hbL⟩ := hdistinctData
  let _ := τ.action
  let _ := Z.coaction
  let _ := L.coaction
  let b : J := ⟨b₀, hb₀⟩
  have hb : F Z b f = f := Hom.ext hbZ
  have hb' : F L b k = 0 := Hom.ext hbL
  refine ⟨k, hk, b, hb, hb', ?_⟩
  rintro ⟨a, ha, ha'⟩
  exact hf (hb.symm.trans (ha.symm.trans (hAnn a (ha'.trans hb'))))

end ClassicalFPP.BottomLayerCartan
