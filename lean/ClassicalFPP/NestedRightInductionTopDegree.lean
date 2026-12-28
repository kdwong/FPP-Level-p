import ClassicalFPP.FiniteDegreeTotalDerived
import ClassicalFPP.NestedDerivedCoinduction
import ClassicalFPP.RightCohomologicalVanishing

noncomputable section

set_option quotPrecheck false

open CategoryTheory CategoryTheory.Limits WithConv LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFour.NestedNormalizedParabolicData

universe u

variable {A₀ B₁ B₂ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B₁] [HopfAlgebra ℂ B₁] [CommRing B₂] [HopfAlgebra ℂ B₂]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {Q₁ : ProperThetaStableParabolic P B₁} [Q₁.ambientPair.Presentation]
  {Q₂ : ProperThetaStableParabolic P B₂} [Q₂.ambientPair.Presentation] (N : NestedNormalizedParabolicData Q₁ Q₂)

local notation "R" => N.relative
local notation "r" => Q₂.compactPairRestriction
local notation "s" => N.fineAmbientCompactRestriction
local notation "F" => zuckermanFunctor (Q := Q₁.ambientPair) Q₂.ambient_preservesBracket
  (s).coordinate.toCoalgHom.toLinearMap
local notation "G" => zuckermanFunctor (Q := Q₂.ambientPair) P.preservesBracket
  (r).coordinate.toCoalgHom.toLinearMap
local notation:max "L" n:arg Z:arg => ((R).rightInductionFunctor Q₂.levi_preservesBracket n).obj Z

set_option maxHeartbeats 600000 in
/-- Middle-degree normalized induction in stages is natural on a family of
inducing modules satisfying the upper bounds. -/
def rightInductionStagesNatIso_of_vanishing {J : Type*} [Category* J]
    (T : J ⥤ Representations.{u} Q₁.leviPair)
    (hu : Q₂.u ≤ Q₁.u)
    (hsum : Q₁.u.toSubmodule = Q₂.u.toSubmodule ⊔ (Q₁.u.toSubmodule ⊓ Q₂.l.toSubmodule))
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hp₁ : AlgebraicPointsSeparate B₁) (l₁ : WithConv (B₁ →ₗ[ℂ] ℂ))
    (hl₁ : CompactHecke.IsLeftIntegral l₁) (h₁ : l₁ (1 : B₁) = 1)
    (hp₂ : AlgebraicPointsSeparate B₂) (l₂ : WithConv (B₂ →ₗ[ℂ] ℂ))
    (hl₂ : CompactHecke.IsLeftIntegral l₂) (h₂ : l₂ (1 : B₂) = 1)
    (hrel : ∀ (Z : J) (n : ℕ), (R).degree < n → IsZero (L n (T.obj Z)))
    (hout : ∀ (Z : J) (a n : ℕ), a < (R).degree → Q₂.degree < n →
      IsZero (Q₂.rightCohomologicalInduction n (L a (T.obj Z)))) :
    T ⋙ Q₁.rightCohomologicalInductionFunctor Q₁.degree ≅
      T ⋙ (R).rightInductionFunctor Q₂.levi_preservesBracket (R).degree ⋙
        Q₂.rightCohomologicalInductionFunctor Q₂.degree := by
  letI := HasDerivedCategory.standard (Representations.{u} Q₁.ambientPair)
  letI := HasDerivedCategory.standard (Representations.{u} Q₂.ambientPair)
  letI := HasDerivedCategory.standard (Representations.{u} P.pairCoordinates)
  letI := enoughInjectives Q₁.ambient_preservesBracket
  letI := enoughInjectives Q₂.ambient_preservesBracket
  letI : (restrictCompactFunctor s).PreservesMonomorphisms := by
    constructor
    intro X Y f hf
    let _ := hf
    exact mono_of_injective _ (injective_of_mono f)
  letI : (F).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (restrictCompactZuckermanAdjunction s Q₂.ambient_preservesBracket)
  let X := T ⋙ Q₁.normalizedCoinductionFunctor
  let E (n : ℕ) := N.normalizedInnerCohomologyNatIso hu hsum hp₁ l₁ hl₁ h₁ hp₂ l₂ hl₂ h₂ n
  have hF (Z : J) (n : ℕ) (hn : (R).degree < n) :
      IsZero (((F).rightDerived n).obj (X.obj Z)) :=
    ((Q₂.normalizedCoinductionFunctor).map_isZero (hrel Z n hn)).of_iso ((E n).app (T.obj Z))
  have hG (Z : J) (a n : ℕ) (ha : a < (R).degree) (hn : Q₂.degree < n) :
      IsZero (((G).rightDerived n).obj (((F).rightDerived a).obj (X.obj Z))) :=
    (hout Z a n ha hn).of_iso (((G).rightDerived n).mapIso ((E a).app (T.obj Z)))
  have hdeg : Q₁.degree = (R).degree + Q₂.degree := (N.degree_add hA hu hsum).trans (Nat.add_comm _ _)
  have hc : ((r).stages s).coordinate = Q₁.restriction := N.compact_eq
  let e : X ⋙ ((F) ⋙ (G)).rightDerived Q₁.degree ≅
      T ⋙ Q₁.rightCohomologicalInductionFunctor Q₁.degree := by
    have α := zuckermanStages_rightDerived r s P.preservesBracket Q₂.ambient_preservesBracket
      Q₁.ambient_preservesBracket Q₁.degree
    rw [hc] at α
    exact Functor.isoWhiskerLeft X α ≪≫ Functor.associator T Q₁.normalizedCoinductionFunctor
      (zuckermanDerived P.preservesBracket Q₁.ambient_preservesBracket
        Q₁.restriction.toCoalgHom.toLinearMap Q₁.degree)
  have e' : X ⋙ ((F) ⋙ (G)).rightDerived Q₁.degree ≅
      X ⋙ (F).rightDerived (R).degree ⋙ (G).rightDerived Q₂.degree := by
    rw [hdeg]
    exact RightDerived.rightDerivedCompositionTopIso (F) (G) X (R).degree Q₂.degree hF hG
  let f := (F).rightDerived (R).degree
  let g := (G).rightDerived Q₂.degree
  let D := (R).rightInductionFunctor Q₂.levi_preservesBracket (R).degree
  exact e.symm ≪≫ e' ≪≫ Functor.associator T Q₁.normalizedCoinductionFunctor (f ⋙ g) ≪≫
    Functor.isoWhiskerLeft T
      ((Functor.associator Q₁.normalizedCoinductionFunctor f g).symm ≪≫
        Functor.isoWhiskerRight (E (R).degree) g ≪≫
        Functor.associator D Q₂.normalizedCoinductionFunctor g)

private def specialize_at_object {A D : Type*} [Category* A] [Category* D]
    (U V : A ⥤ D) (p q : A → Prop)
    (E : ∀ T : Discrete PUnit.{1} ⥤ A, (∀ i, p (T.obj i)) → (∀ i, q (T.obj i)) →
      (T ⋙ U ≅ T ⋙ V))
    (Z : A) (hp : p Z) (hq : q Z) : U.obj Z ≅ V.obj Z :=
  (E ((Functor.const (Discrete PUnit.{1})).obj Z) (fun _ ↦ hp) (fun _ ↦ hq)).app ⟨PUnit.unit⟩

/-- The comparison at a single module requires the bounds only for that
module and its relative cohomology. -/
def rightInductionStagesIsoObj_of_vanishing
    (hu : Q₂.u ≤ Q₁.u)
    (hsum : Q₁.u.toSubmodule = Q₂.u.toSubmodule ⊔ (Q₁.u.toSubmodule ⊓ Q₂.l.toSubmodule))
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hp₁ : AlgebraicPointsSeparate B₁) (l₁ : WithConv (B₁ →ₗ[ℂ] ℂ))
    (hl₁ : CompactHecke.IsLeftIntegral l₁) (h₁ : l₁ (1 : B₁) = 1)
    (hp₂ : AlgebraicPointsSeparate B₂) (l₂ : WithConv (B₂ →ₗ[ℂ] ℂ))
    (hl₂ : CompactHecke.IsLeftIntegral l₂) (h₂ : l₂ (1 : B₂) = 1)
    (Z : Representations.{u} Q₁.leviPair)
    (hrel : ∀ n : ℕ, (R).degree < n → IsZero (L n Z))
    (hout : ∀ a n : ℕ, a < (R).degree → Q₂.degree < n → IsZero (Q₂.rightCohomologicalInduction n (L a Z))) :
    Q₁.rightCohomologicalInduction Q₁.degree Z ≅
      Q₂.rightCohomologicalInduction Q₂.degree (L (R).degree Z) :=
  specialize_at_object (Q₁.rightCohomologicalInductionFunctor Q₁.degree)
    ((R).rightInductionFunctor Q₂.levi_preservesBracket (R).degree ⋙
      Q₂.rightCohomologicalInductionFunctor Q₂.degree)
    (fun W ↦ ∀ n : ℕ, (R).degree < n → IsZero (L n W))
    (fun W ↦ ∀ a n : ℕ, a < (R).degree → Q₂.degree < n →
      IsZero (Q₂.rightCohomologicalInduction n (L a W)))
    (fun T ↦ N.rightInductionStagesNatIso_of_vanishing T
      hu hsum hA hp₁ l₁ hl₁ h₁ hp₂ l₂ hl₂ h₂) Z hrel hout

end ClassicalFPP.SectionFour.NestedNormalizedParabolicData

namespace ClassicalFPP.BottomLayerCartan

open LieModule SectionFour

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P} (C : BottomLayerCartan D Q)

/-- A proper parabolic cannot contain the parabolic attached to a zero
projected parameter. -/
theorem ne_zero_of_containsLambdaAParabolic (a : C.Weight) (h : C.ContainsLambdaAParabolic a) : a ≠ 0 := by
  intro ha
  have hn (α : Q.C.h.root) : 0 ≤ (α.1 Q.grading).re := h α (by simp [ha])
  have hbot : Q.oppositeRadical.toSubmodule = ⊥ := by
    apply bot_unique
    simp only [ProperThetaStableParabolic.oppositeRadical, positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun χ ↦ iSup_le fun hχ ↦ ?_
    by_cases hsp : rootSpace Q.C.h (χ : Q.C.h → ℂ) = ⊥
    · simp only [hsp, LieSubmodule.bot_toSubmodule, bot_le]
    · let α : LieModule.Weight ℂ Q.C.h (ℂ ⊗[ℝ] g₀) := ⟨χ, hsp⟩
      have hα : α.IsNonZero := by
        intro hz
        have he : χ = 0 := DFunLike.coe_injective hz
        simp only [he, LinearMap.zero_apply, Complex.zero_re, lt_self_iff_false] at hχ
      let β : Q.C.h.root := ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα⟩⟩
      have he := hn β
      change 0 ≤ (χ Q.grading).re at he
      rw [map_neg, Complex.neg_re, neg_pos] at hχ
      exact (not_lt_of_ge he hχ).elim
  have htop := Q.isCompl_parabolic_oppositeRadical.sup_eq_top
  rw [hbot, sup_bot_eq] at htop
  apply Q.proper
  apply SetLike.ext
  intro x
  change x ∈ Q.q.toSubmodule ↔ x ∈ (⊤ : Submodule ℂ (ℂ ⊗[ℝ] g₀))
  rw [htop]

variable (a : C.Weight) (ha : C.Dominant (fun _ ↦ True) a) (h : C.ContainsLambdaAParabolic a)

local notation "R" => C.projectedParameterParabolic a ha (C.ne_zero_of_containsLambdaAParabolic a h)
local notation "hc" => C.projectedParameterCompactStabilizer_connected a
local notation "hp" => C.projectedParameterCompactStabilizer_pointsSeparate_of_connected a hc
local notation "N" => C.projectedNestedParabolic a ha (C.ne_zero_of_containsLambdaAParabolic a h) h hp hc

/-- The projected parabolic for the prescribed parameter is covered by the
middle-degree stages comparison, with bounds on its actual relative modules. -/
def projectedRightInductionStagesIsoObj_of_vanishing
    (l₁ : WithConv (C.projectedParameterCompactStabilizer a →ₗ[ℂ] ℂ))
    (hl₁ : CompactHecke.IsLeftIntegral l₁) (h₁ : l₁ 1 = 1)
    (l₂ : WithConv (B →ₗ[ℂ] ℂ)) (hl₂ : CompactHecke.IsLeftIntegral l₂) (h₂ : l₂ 1 = 1)
    (Z : Representations.{u} (R).leviPair)
    (hrel : ∀ n : ℕ, (N).relative.degree < n →
      IsZero (((N).relative.rightInductionFunctor Q.levi_preservesBracket n).obj Z))
    (hout : ∀ j n : ℕ, j < (N).relative.degree → Q.degree < n →
      IsZero (Q.rightCohomologicalInduction n (((N).relative.rightInductionFunctor Q.levi_preservesBracket j).obj Z))) :
    (R).rightCohomologicalInduction (R).degree Z ≅ Q.rightCohomologicalInduction Q.degree
      (((N).relative.rightInductionFunctor Q.levi_preservesBracket (N).relative.degree).obj Z) := by
  have hs := C.projectedParameterRadical_split a ha (C.ne_zero_of_containsLambdaAParabolic a h) h
  have hu : Q.u ≤ (R).u := by
    change Q.u.toSubmodule ≤ (R).u.toSubmodule
    rw [hs]
    exact le_sup_left
  exact (N).rightInductionStagesIsoObj_of_vanishing hu hs C.ambientPoints hp l₁ hl₁ h₁
    C.leviPoints l₂ hl₂ h₂ Z hrel hout

end ClassicalFPP.BottomLayerCartan
