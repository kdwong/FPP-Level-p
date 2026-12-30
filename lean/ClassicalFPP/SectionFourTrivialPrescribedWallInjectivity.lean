import ClassicalFPP.SectionFourTrivialPrescribedWallNativeRestriction
import ClassicalFPP.SectionFourTrivialActualWallEvaluation
import ClassicalFPP.SectionFourTrivialAllPointMorphisms

noncomputable section

set_option quotPrecheck false

open LieAlgebra Langlands.RealCoveringGroups Representation TauCeti.Comodule WithConv
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3500000
set_option maxRecDepth 2400
set_option cleanup.letToHave false

namespace ClassicalFPP.SectionFour

open private prescribedComplementaryNativeStage from
  ClassicalFPP.SectionFourTrivialPrescribedStageModules

set_option allowUnsafeReducibility true in
attribute [local reducible] prescribedComplementaryNativeStage
  prescribedComplementaryStandardModule prescribedComplementaryNativeEvaluation

open private prescribedWallEvaluatedStandard from
  ClassicalFPP.SectionFourTrivialPrescribedWallModules

set_option allowUnsafeReducibility true in
attribute [local reducible] prescribedWallEvaluatedStandard evaluatedNormalizedInduction
set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

set_option allowUnsafeReducibility true in
attribute [local reducible] prescribedWallRelativeEvaluation prescribedWallRestrictionMap


private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

local notation:max "B" a:arg => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a)
local notation:max "r" a:arg => lemma47SplitCompactComplexRestriction a

variable {r₀ m₀ R₀ j₀ b₀ : ℕ}

local notation "n₀" => r₀ + 1
local notation "J₀" => Lemma47SplitBlock R₀ j₀ b₀
local notation "I₀" => @lemma47SplitBlockAxes R₀ j₀ b₀
local notation "C₀" => compactSymplecticCoordinateAlgebra n₀

variable (e₀ : Fin m₀ ⊕ Sigma (@lemma47SplitBlockAxes R₀ j₀ b₀) ≃ Fin (r₀ + 1))
    (g₀ : Lemma47SplitBlock R₀ j₀ b₀ → ℝ)
    (hg₀ : ∀ j, 0 < g₀ j) (hi₀ : Function.Injective g₀) (S₀ : Finset (Fin b₀))

local notation "x₀" => lemma47SplitAxis I₀ e₀ g₀

variable
    (s₀ : ComplementaryWallSequence (lemma47SplitAxis (@lemma47SplitBlockAxes R₀ j₀ b₀) e₀ g₀)
      (S₀.map (plateauTrivialLineAxis e₀)))
    (hr₀ : ∀ a b : Fin (r₀ + 1) ⊕ Fin (r₀ + 1),
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S₀.map (plateauTrivialLineAxis e₀))) a <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S₀.map (plateauTrivialLineAxis e₀))) b →
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (lemma47SplitAxis (@lemma47SplitBlockAxes R₀ j₀ b₀) e₀ g₀) a <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (lemma47SplitAxis (@lemma47SplitBlockAxes R₀ j₀ b₀) e₀ g₀) b)
    (Z₀ : Representations (lemma47SplitLeviPair (lemma47SplitAxis (@lemma47SplitBlockAxes R₀ j₀ b₀) e₀ g₀)))
    (k₀ : Fin (complementaryWallTimes (lemma47SplitAxis (@lemma47SplitBlockAxes R₀ j₀ b₀) e₀ g₀)
      (S₀.map (plateauTrivialLineAxis e₀))).card)
    (t : Lemma47SplitBlock R₀ j₀ b₀ → ℂ) (v : ℂ)

local notation "y₀" => s₀.descendingWall k₀
local notation:max "X" target:arg => prescribedComplementaryStandardModule e₀ g₀ hg₀ hi₀ S₀ s₀ hr₀ Z₀ t v
  (.some (complementaryFineIndex e₀ g₀ S₀ k₀ target))
local notation:max "V₀" target:arg => prescribedWallRelativeStandardModule e₀ g₀ hg₀ hi₀ S₀ s₀ hr₀ Z₀ k₀ target t v
local notation:max "R₀'" target:arg => prescribedWallRestrictionMap e₀ g₀ hg₀ hi₀ S₀ s₀ hr₀ Z₀ k₀ target t v
local notation "ε" => prescribedWallRelativeEvaluation e₀ g₀ hg₀ hi₀ S₀ s₀ hr₀ Z₀ k₀ false t v
local notation "κ" => complexPointHom C₀
local notation:max "ρ" c:arg => pointRepresentation c

/-- Rank-one restriction and the test on the contributing irreducible
compact summands imply injectivity of the actual adjacent operator. -/
theorem prescribedWall_adjacent_injective
    {G : Type} [Fintype G] [DecidableEq G] (label : Option J₀ → G)
    (hlabel : ∀ a b, |y₀ a| = |y₀ b| →
      (label ∘ lemma47ProductBlockLabel (n := r₀) e₀) a =
        (label ∘ lemma47ProductBlockLabel (n := r₀) e₀) b)
    (τ : CompactType C₀) (A : (X false) ⟶ (X true)) (T : (V₀ false) ⟶ (V₀ true))
    (hKS : ∀ u, R₀' true (Representations.linearMap A u) = Representations.linearMap T (R₀' false u))
    (hLocal :
      let θ := matrixBlockPointRepresentation (label ∘ lemma47ProductBlockLabel (n := r₀) e₀) τ.action
      ∀ (j : WithConv ((B y₀) →ₐ[ℂ] ℂ) →* matrixBlockPoints
          (label ∘ lemma47ProductBlockLabel (n := r₀) e₀))
        (a : Representation.Equiv (θ.comp j) ((ρ τ.action).comp (BialgHom.mapDomain (r y₀)))),
        (∀ k, matrixBlockPointsEmbedding (label ∘ lemma47ProductBlockLabel (n := r₀) e₀) (j k) =
          (lemma47CompactIsotropicFrame e₀)⁻¹ * lemma47SignedWallNativePoint y₀ k *
            lemma47CompactIsotropicFrame e₀) →
        (∀ u, a u = (ρ τ.action)
          (lemma47NativePointOfMatrix n₀ (lemma47CompactIsotropicFrame e₀)) u) →
        ∀
        (f : Representation.IntertwiningMap (θ.comp j) (ρ (V₀ false).coaction))
        (D : Subrepresentation θ), IsAtom D →
        ∀ F : (Fin τ.dim → ℂ) →ₗ[ℂ] Z₀.V,
          (∀ p : (B x₀) →ₐ[ℂ] ℂ, ∀ u,
            F (atPoint (p.comp (r x₀).toAlgHom) τ.action u) = atPoint p Z₀.coaction (F u)) →
          (∀ u, ε (f u) = F ((ρ τ.action)
            (lemma47NativePointOfMatrix n₀ (lemma47CompactIsotropicFrame e₀)) u)) →
          (∃ u : Fin τ.dim → ℂ, u ∈ D.toSubmodule ∧ ε (f u) ≠ 0) →
          ∃ u : Fin τ.dim → ℂ, u ∈ D.toSubmodule ∧ Representations.linearMap T (f u) ≠ 0) :
    Function.Injective (Representations.compactMultiplicityMap
      (P := (originalSymplecticCartanPair n₀).pairCoordinates)
      κ ((ρ τ.action).comp κ) («X» := X false) (Y := X true) A) := by
  let p := Option.some (complementaryFineIndex e₀ g₀ S₀ k₀ false)
  let a := prescribedComplementaryFlags e₀ g₀ S₀ s₀ p
  let D := prescribedFineCoefficient e₀ g₀ hg₀ hi₀ S₀ s₀ hr₀ Z₀ p
  let q := prescribedFineDeterminantGrades e₀ g₀ S₀ s₀ p
  refine (lemma47_framed_wall_factor_injective e₀ a q label y₀ hlabel τ
    (plateauTrivialLineParameters S₀ t v) D.inducing).elim fun j hj ↦ ?_
  refine hj.elim fun E hE ↦ ?_
  let ev := prescribedWallNativeEvaluation e₀ g₀ hg₀ hi₀ S₀ s₀ hr₀ Z₀ k₀ false t v
  let transport : D.inducing.V ≃ₗ[ℂ] Z₀.V := D.equiv.symm
  have hnative :=
    prescribedWallRestrictionMap_nativeEvaluation e₀ g₀ hg₀ hi₀ S₀ s₀ hr₀ Z₀ k₀ false t v
  have heval_transport := hnative.1
  have hev' := hnative.2
  let T₁ := restrictMorphismToAllPoints («X» := V₀ false) (Y := V₀ true) T
  let A₁ := restrictMorphismToAllPoints («X» := X false) (Y := X true) A
  have hKS₁ (u : (X false).V) : R₀' true (A₁ u) = T₁ (R₀' false u) := hKS u
  let θ := matrixBlockPointRepresentation (label ∘ lemma47ProductBlockLabel (n := r₀) e₀) τ.action
  let frame := (ρ τ.action) (lemma47NativePointOfMatrix n₀ (lemma47CompactIsotropicFrame e₀))
  have hLocalAt := hLocal j E hE.1 hE.2.1
  have hTransport (u : (V₀ false).V) : ε u = transport (ev u) :=
    LinearMap.congr_fun heval_transport u
  have hLocal' (f : Representation.IntertwiningMap (θ.comp j) (ρ (V₀ false).coaction))
      (U : Subrepresentation θ) (hU : IsAtom U) (F : (Fin τ.dim → ℂ) →ₗ[ℂ] D.inducing.V)
      (hF : ∀ p : (B a) →ₐ[ℂ] ℂ, ∀ u,
        F (atPoint (p.comp (r a).toAlgHom) τ.action u) = atPoint p D.inducing.coaction (F u))
      (hEv : ∀ u, ev (f u) = F (frame u))
      (hu : ∃ u : Fin τ.dim → ℂ, u ∈ U.toSubmodule ∧ ev (f u) ≠ 0) :
      ∃ u : Fin τ.dim → ℂ, u ∈ U.toSubmodule ∧ T₁ (f u) ≠ 0 := by
    let F₀ : (Fin τ.dim → ℂ) →ₗ[ℂ] Z₀.V := transport.toLinearMap.comp F
    have hF₀ (p : (B x₀) →ₐ[ℂ] ℂ) (u : Fin τ.dim → ℂ) :
        F₀ (atPoint (p.comp (r x₀).toAlgHom) τ.action u) = atPoint p Z₀.coaction (F₀ u) :=
      AssociatedFineCoefficient.originalEvaluation_equivariant e₀ g₀ D τ.action F hF p u
    have hE₀ (u : Fin τ.dim → ℂ) : ε (f u) = F₀ (frame u) :=
      (hTransport (f u)).trans (congrArg transport (hEv u))
    refine hu.elim fun u hu ↦ ?_
    have hne := hu.2
    have hne₀ : ε (f u) ≠ 0 := fun hz ↦
      hne (transport.map_eq_zero_iff.mp ((hTransport (f u)).symm.trans hz))
    exact hLocalAt f U hU F₀ hF₀ hE₀ ⟨u, hu.1, hne₀⟩
  have hinj : Function.Injective
      (IntertwiningMap.llcomp (ρ τ.action) (ρ (X false).coaction) (ρ (X true).coaction) A₁) :=
    hE.2.2 (T := (X true).V) (U := (V₀ false).V) (V := (V₀ true).V)
      (ρ (X true).coaction) (ρ (V₀ false).coaction) (ρ (V₀ true).coaction)
      (R₀' false) (R₀' true) T₁ A₁ ev hev' hKS₁ hLocal'
  exact compactMultiplicity_injective_of_pointMorphism κ
    (compactOriginalRealPoints_separating_family n₀) τ.action («X» := X false) (Y := X true) A hinj

end ClassicalFPP.SectionFour
