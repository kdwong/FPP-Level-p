import ClassicalFPP.SectionFourTrivialPrescribedIntermediateRestriction
import ClassicalFPP.SectionFourTrivialRelativeEvaluationSeparation
import ClassicalFPP.SectionFourTrivialIntermediateComparison
import ClassicalFPP.SectionFourSplitFlagEvaluation

/-! Normalized induction of a morphism on a common wall Levi. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option cleanup.letToHave false
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

section Maps
variable {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
    (O : OrdinaryInduction.NormalizedData P L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter O.parabolicData.parabolicPair)
    {X Y : Representations.{0} P} {U V : Representations.{0} L}

/-- Restriction to the Levi is evaluation at the identity after induction in stages. -/
def IsStageRestriction (R : X.V →ₗ[ℂ] U.V) : Prop :=
  ∃ e : X ≅ (O.parameterFunctor χ hP).obj U,
    (O.parameterEvaluation hP χ U).comp (Representations.linearMap e.hom) = R

/-- For a morphism of the relative inductions, functoriality gives a morphism
of the full inductions and the required restriction identity. -/
theorem induced_operator_restricts
    (R : X.V →ₗ[ℂ] U.V) (S : Y.V →ₗ[ℂ] V.V)
    (hr : IsStageRestriction O hP χ (X := X) (U := U) R)
    (hs : IsStageRestriction O hP χ (X := Y) (U := V) S)
    (T : U ⟶ V) : ∃ a : X ⟶ Y, RestrictsToOperator X Y U V a T R S := by
  obtain ⟨e, rfl⟩ := hr
  obtain ⟨f, rfl⟩ := hs
  let F := O.parameterFunctor χ hP
  refine ⟨e.hom ≫ F.map T ≫ f.inv, fun x ↦ ?_⟩
  let y := Representations.linearMap (F.map T) (Representations.linearMap e.hom x)
  have h : Representations.linearMap f.hom (Representations.linearMap f.inv y) = y :=
    LinearMap.congr_fun (congrArg Representations.linearMap f.inv_hom_id) y
  exact (congrArg (O.parameterEvaluation hP χ V) h).trans
    (LinearMap.congr_fun (O.parameterEvaluation_map hP χ U T) (Representations.linearMap e.hom x))

theorem isStageRestriction_of_evaluation (hχ : (χ.value : B) = 1)
    {E : Type} [AddCommGroup E] [Module ℂ E]
    (ε : U.V →ₗ[ℂ] E)
    (hsep : ∀ v : U.V, (∀ k : WithConv (B →ₐ[ℂ] ℂ), ε (atPoint k.ofConv U.coaction v) = 0) → v = 0)
    (R : X.V →ₗ[ℂ] U.V)
    (hR : ∀ (k : B →ₐ[ℂ] ℂ) x, R (atPoint (k.comp O.parabolicData.compact.coordinate.toAlgHom)
      X.coaction x) = atPoint k U.coaction (R x))
    (e : X ≅ (O.parameterFunctor χ hP).obj U)
    (he : ∀ x, ε (O.parameterEvaluation hP χ U (Representations.linearMap e.hom x)) = ε (R x)) :
    IsStageRestriction O hP χ (X := X) (U := U) R := by
  refine ⟨e, LinearMap.ext fun x ↦ sub_eq_zero.mp (hsep _ ?_)⟩
  intro k
  have hj := atPoint_natural (k.ofConv.comp O.parabolicData.compact.coordinate.toAlgHom)
    (Representations.linearMap e.hom) (Representations.morphism_intertwines e.hom).2.symm x
  simp only [map_sub, LinearMap.comp_apply, O.parameterEvaluation_atPoint hP χ U hχ,
    hj, ← hR, he, sub_self]

theorem isStageRestriction_via_transport {X' : Representations.{0} P} (hX : X = X')
    (hχ : (χ.value : B) = 1)
    {E : Type} [AddCommGroup E] [Module ℂ E] (ε : U.V →ₗ[ℂ] E) (η : X'.V →ₗ[ℂ] E)
    (hsep : ∀ v : U.V, (∀ k : WithConv (B →ₐ[ℂ] ℂ), ε (atPoint k.ofConv U.coaction v) = 0) → v = 0)
    (r : A →ₐc[ℂ] B) (hr : r = O.parabolicData.compact.coordinate)
    (R : Representation.IntertwiningMap
      ((pointRepresentation X.coaction).comp (BialgHom.mapDomain r))
      (pointRepresentation U.coaction))
    (hR : ∀ x, ε (R x) = transportAmbientEvaluation hX η x)
    (h : ∃ e : X' ≅ (O.parameterFunctor χ hP).obj U,
      (ε.comp (O.parameterEvaluation hP χ U)).comp (Representations.linearMap e.hom) = η) :
    IsStageRestriction O hP χ (X := X) (U := U) R.toLinearMap := by
  subst r
  subst X'
  obtain ⟨e, he⟩ := h
  exact isStageRestriction_of_evaluation O hP χ (U := U) (X := X) hχ ε hsep R.toLinearMap
    (fun k x ↦ R.isIntertwining _ _ (WithConv.toConv k) x) e
    (fun x ↦ (LinearMap.congr_fun he x).trans (hR x).symm)


/-- A restriction commuting with the smaller evaluation agrees with
the normalized outer evaluation in the induction-in-stages theorem. -/
theorem restriction_of_stagedEvaluation
    {C m : Type} [CommRing C] [HopfAlgebra ℂ C] [LieRing m] [LieAlgebra ℂ m]
    {Q : GKCoordinates C m} [Q.Presentation] (M : OrdinaryInduction.NormalizedData L Q)
    (hL : EnvelopingCoaction.PreservesBracket L.adjoint)
    (ξ : PairCharacter M.parabolicData.parabolicPair)
    (F : OrdinaryInduction.NormalizedData P Q)
    (ν : PairCharacter F.parabolicData.parabolicPair)
    (Z : Representations.{0} Q)
    (st : O.StagedEvaluation M hP hL χ ξ Z F ν)
    (hχ : (χ.value : B) = 1) (hB : AlgebraicPointsSeparate B)
    (hspan : M.parabolicData.parabolic.toSubmodule ⊔ L.inclusion.range.toSubmodule = ⊤)
    (hX : X = (F.parameterFunctor ν hP).obj Z)
    (r : A →ₐc[ℂ] B) (hr : r = O.parabolicData.compact.coordinate)
    (R : Representation.IntertwiningMap
      ((pointRepresentation X.coaction).comp (BialgHom.mapDomain r))
      (pointRepresentation ((M.parameterFunctor ξ hL).obj Z).coaction))
    (hR : ∀ x, M.parameterEvaluation hL ξ Z (R x) =
      transportAmbientEvaluation hX (F.parameterEvaluation hP ν Z) x) :
    IsStageRestriction O hP χ (X := X) (U := (M.parameterFunctor ξ hL).obj Z) R.toLinearMap :=
  isStageRestriction_via_transport O hP χ (X := X) (U := (M.parameterFunctor ξ hL).obj Z)
    (E := Z.V) hX hχ (M.parameterEvaluation hL ξ Z) (F.parameterEvaluation hP ν Z)
    (M.parameterEvaluation_orbit_separating hL Z ξ hB hspan) r hr R hR st

end Maps

section Split
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} (d c : Fin n → ℝ)
local notation:max "B" t:arg => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate t)
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
variable (h : ∀ u v, w c u < w c v → w d u < w d v)
    (f : B c →ₐc[ℂ] B d) (hf : f.comp (lemma47SplitCompactComplexRestriction c) = lemma47SplitCompactComplexRestriction d)
    (hB : AlgebraicPointsSeparate (B d))
set_option maxHeartbeats 1200000

/-- The fine character is unchanged by projection to a coarser Levi, since
the difference belongs to the radical of the fine parabolic. -/
theorem splitWall_character_projection (χ : PairCharacter (lemma47SplitParabolicPair d))
    (X : lemma47OriginalSplitParabolicLie n d) :
    χ.differential X = χ.differential (splitStageToFine d c (splitStageProjection d c h X)) := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  obtain ⟨Y, Z, hYZ⟩ := lemma47SplitLeviProjection_kernel_exists_bracket d
    (X - splitStageToFine d c (splitStageProjection d c h X))
    (by rw [map_sub, splitStage_projection_comp, sub_self])
  rw [← hYZ, LieHom.map_lie, Ring.lie_def, mul_comm, sub_self]

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

local notation "P" => originalSymplecticCartanPair n
local notation "O" => lemma47SplitNormalizedData c
local notation "F" => lemma47SplitNormalizedData d
local notation "M" => lemma47SplitWallNormalizedData d c f hf hB h
local notation "χ₀" => zeroPrincipalStageParameter c (fun _ ↦ 0)
local notation "hL" => lemma47SplitWallLevi_preservesBracket c

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxRecDepth 2400
set_option maxHeartbeats 800000
set_option Elab.async false
include h

/-- Evaluation on the smaller parabolic determines the restriction to the
wall Levi, including the normalization by the two half-densities. -/
theorem splitWall_isStageRestriction (χ : PairCharacter (lemma47SplitParabolicPair d))
    (hχ : (χ.value : B d) = 1) (Z : Representations.{0} (lemma47SplitLeviPair d))
    {X : Representations.{0} (P).pairCoordinates}
    (hX : X = ((F).parameterFunctor χ (P).preservesBracket).obj Z)
    (R : Representation.IntertwiningMap
      ((pointRepresentation X.coaction).comp (BialgHom.mapDomain (lemma47SplitCompactComplexRestriction c)))
      (pointRepresentation (((M).parameterFunctor (splitStageInnerParameter d c f hf hB χ) hL).obj Z).coaction))
    (hR : ∀ x, (M).parameterEvaluation hL (splitStageInnerParameter d c f hf hB χ) Z (R x) =
      transportAmbientEvaluation hX ((F).parameterEvaluation (P).preservesBracket χ Z) x) :
    IsStageRestriction O (P).preservesBracket χ₀ (X := X)
      (U := ((M).parameterFunctor (splitStageInnerParameter d c f hf hB χ) hL).obj Z) R.toLinearMap := by
  have hAdd : ∀ X : lemma47OriginalSplitParabolicLie n d,
      χ.differential X = (χ₀).differential (splitStageInclusion d c h X) +
        χ.differential (splitStageToFine d c (splitStageProjection d c h X)) := by
    intro X
    rw [zeroPrincipalStageParameter_differential c (fun _ ↦ 0) (fun _ ↦ (neg_zero : -(0 : ℂ) = 0).symm)]
    simp only [zero_mul, Finset.sum_const_zero, zero_add]
    exact splitWall_character_projection d c h χ X
  exact restriction_of_stagedEvaluation O (P).preservesBracket χ₀ (X := X)
    M hL (splitStageInnerParameter d c f hf hB χ) F χ Z
    (splitStage_exists_iso d c h f hf hB χ₀ χ χ rfl hχ hχ hAdd Z) rfl
    (lemma47WallCompactAlgebraicPointsSeparate c) (lemma47Split_relative_compact_span d c)
    hX (lemma47SplitCompactComplexRestriction c) rfl R hR

end Split
end ClassicalFPP.SectionFour
