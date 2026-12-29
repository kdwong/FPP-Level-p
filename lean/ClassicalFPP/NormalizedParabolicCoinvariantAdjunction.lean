import ClassicalFPP.ParabolicCoinvariantAdjunction
import ClassicalFPP.RightCohomologicalFunctor
import SharedGK.CharacterTwists.Characters
import ClassicalFPP.CompactBernsteinProjectivity
import ClassicalFPP.ResolutionExt

/-! The nilradical coinvariant functor with inverse determinant twist
is left adjoint to degree-zero normalized right cohomological induction. -/

noncomputable section

set_option quotPrecheck false

open CategoryTheory CategoryTheory.Limits WithConv LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]


/-- The full positive-nilradical determinant as a character of the Levi pair. -/
def radicalPairCharacter : PairCharacter Q.leviPair where
  value := ⟨Q.determinantCharacter, Q.determinantCharacter_groupLike⟩
  differential :=
    { toLinearMap := Q.determinantTrace
      map_lie' := by
        intro x y
        let j := LieSubalgebra.inclusion Q.levi_le_parabolic
        change Q.determinantTrace ⁅x, y⁆ = ⁅Q.determinantTrace x, Q.determinantTrace y⁆
        rw [Ring.lie_def, mul_comm, sub_self]
        change LinearMap.trace ℂ Q.u (Q.radicalAction (j ⁅x, y⁆)) = 0
        rw [LieHom.map_lie, LieHom.map_lie, LinearMap.trace_lie] }
  adjoint := Q.determinantTrace_rational
  tangent := Q.determinantTrace_tangent

local notation "χ" => Q.radicalPairCharacter
local notation "Tw" => characterTwistFunctor (χ)
local notation "Un" => characterTwistFunctor (inversePairCharacter (χ))
local notation "Infl" => Q.parabolicInflationFunctor

/-- Lie restriction from the ambient pair with the compact Levi group
to the parabolic pair, with the same compact group. -/
abbrev parabolicRestriction : (Representations.{u} Q.ambientPair) ⥤ (Representations.{u} Q.parabolicPair) :=
  restrictLieFunctor Q.q.incl Q.parabolic_inclusion Q.parabolic_adjoint

instance : Q.parabolicRestriction.Additive where
  map_add {_ _} _ _ := hom_ext rfl

local notation "Coind" => Q.lieCoinductionFunctor
local notation "Res" => restrictCompactFunctor Q.compactPairRestriction
local notation "Γ" => zuckermanFunctor (Q := Q.ambientPair) P.preservesBracket
  Q.restriction.toCoalgHom.toLinearMap

private def determinantIso (Z : Representations.{u} Q.leviPair) :
    (Tw).obj Z ≅ Q.normalizedLevi Z := by
  refine isoOfLinearEquiv (LinearEquiv.refl ℂ Z.V) ⟨?_, ?_⟩
  · intro x v
    exact (pairCharacterTwist_action (χ) Z x v).trans
      (Q.leviDeterminantTwist_apply Z.action x v).symm
  · change (Q.normalizedLevi Z).coact.comp LinearMap.id =
      (TensorProduct.map LinearMap.id LinearMap.id).comp ((Tw).obj Z).coact
    rw [TensorProduct.map_id, LinearMap.id_comp, LinearMap.comp_id]
    change (Q.normalizedLevi Z).coact = (pairCharacterTwist (χ) Z).coact
    rw [normalizedLevi_coact, pairCharacterTwist_coact]
    rfl

/-- The character of the radical gives the prescribed determinant twist. -/
def determinantNaturalIso : (Tw) ≅ Q.determinantFunctor :=
  NatIso.ofComponents Q.determinantIso (fun _ ↦ hom_ext rfl)

/-- Inflating the determinant isomorphism and applying the Lie right adjoint
identifies the two descriptions of normalized coinduction. -/
def normalizedCoinductionAdjointComparison :
    ((Tw) ⋙ (Infl)) ⋙ (Coind) ≅ Q.normalizedCoinductionFunctor := by
  unfold normalizedCoinductionFunctor
  exact Functor.isoWhiskerRight (Functor.isoWhiskerRight Q.determinantNaturalIso (Infl))
    (Coind) ≪≫ Functor.associator Q.determinantFunctor (Infl) (Coind)

/-- Compact and Lie restriction, followed by nilradical coinvariants and
the inverse determinant twist. -/
def normalizedParabolicCoinvariantFunctor (hB : AlgebraicPointsSeparate B) :
    Representations.{u} P.pairCoordinates ⥤ (Representations.{u} Q.leviPair) :=
  (Res) ⋙ Q.parabolicRestriction ⋙ Q.parabolicRadicalCoinvariantFunctor hB ⋙ (Un)

set_option maxHeartbeats 1400000 in
/-- The degree-zero adjunction for the normalized right induction of this parabolic. -/
def normalizedParabolicCoinvariantAdjunction (hB : AlgebraicPointsSeparate B) :
    Q.normalizedParabolicCoinvariantFunctor hB ⊣ Q.rightCohomologicalInductionFunctor 0 := by
  let a := restrictCompactZuckermanAdjunction Q.compactPairRestriction P.preservesBracket
  let b := RationalCoinduction.lieCoinductionAdjunction Q.q Q.ambientPair Q.parabolicPair
    Q.ambient_preservesBracket Q.parabolic_adjoint Q.parabolic_inclusion
  let c := Q.parabolicRadicalCoinvariantAdjunction hB
  let d := (untwistEquivalence (χ)).toAdjunction
  let e := a.comp (b.comp (c.comp d))
  letI := enoughInjectives Q.ambient_preservesBracket
  letI : (Γ).IsRightAdjoint := a.isRightAdjoint
  let iz : Q.rightCohomologicalInductionFunctor 0 ≅ Q.normalizedCoinductionFunctor ⋙ (Γ) :=
    Functor.isoWhiskerLeft Q.normalizedCoinductionFunctor (Γ).rightDerivedZeroIsoSelf
  exact e.ofNatIsoRight
    (Functor.isoWhiskerRight Q.normalizedCoinductionAdjointComparison (Γ) ≪≫ iz.symm)

/-- Compact-finite rational coinduction of a parabolic joint module,
before deriving and before imposing a nilradical-trivial inducing coefficient. -/
abbrev parabolicZuckermanCoinduction : (Representations.{u} Q.parabolicPair) ⥤ Representations.{u} P.pairCoordinates :=
  (Coind) ⋙ (Γ)

/-- The adjunction before imposing the trivial nilradical action on the
coefficient. The counit is evaluation at the identity in the enveloping
algebra after compact restriction. -/
def parabolicZuckermanCoinductionAdjunction :
    ((Res) ⋙ Q.parabolicRestriction) ⊣ Q.parabolicZuckermanCoinduction :=
  (restrictCompactZuckermanAdjunction Q.compactPairRestriction P.preservesBracket).comp
    (RationalCoinduction.lieCoinductionAdjunction Q.q Q.ambientPair Q.parabolicPair
      Q.ambient_preservesBracket Q.parabolic_adjoint Q.parabolic_inclusion)

/-- Evaluation of a compact-finite coinduced coefficient in the
parabolic pair, before passage to cohomology. -/
abbrev parabolicZuckermanCoinductionCounit :
    (Q.parabolicZuckermanCoinduction ⋙ ((Res) ⋙ Q.parabolicRestriction)) ⟶ 𝟭 (Representations.{u} Q.parabolicPair) :=
  Q.parabolicZuckermanCoinductionAdjunction.counit

/-- On vectors, the composite counit is compact evaluation followed
by evaluation at the enveloping-algebra unit. -/
theorem parabolicZuckermanCoinductionCounit_apply (X : (Representations.{u} Q.parabolicPair)) (x : ((Q.parabolicZuckermanCoinduction).obj X).V) :
    linearMap (Q.parabolicZuckermanCoinductionCounit.app X) x =
      RationalCoinduction.evaluation.{u, u, u} Q.q X Q.ambient_preservesBracket
        (linearMap ((restrictCompactZuckermanAdjunction Q.compactPairRestriction
          P.preservesBracket).counit.app ((Coind).obj X)) x) := by
  unfold parabolicZuckermanCoinductionCounit parabolicZuckermanCoinductionAdjunction
  rw [Adjunction.comp_counit_app]
  rfl

/-- Rational parabolic coinduction is additive. -/
instance : (Coind).Additive :=
  (RationalCoinduction.lieCoinductionAdjunction Q.q Q.ambientPair Q.parabolicPair
    Q.ambient_preservesBracket Q.parabolic_adjoint Q.parabolic_inclusion).right_adjoint_additive

/-- Parabolic coinduction preserves homology. -/
theorem parabolicLieCoinduction_preservesHomology
    (hB : AlgebraicPointsSeparate B) (l : WithConv (B →ₗ[ℂ] ℂ))
    (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1) :
    (Coind).PreservesHomology := by
  let b := RationalCoinduction.lieCoinductionAdjunction Q.q Q.ambientPair Q.parabolicPair
    Q.ambient_preservesBracket Q.parabolic_adjoint Q.parabolic_inclusion
  letI : (Coind).IsRightAdjoint := b.isRightAdjoint
  letI : (Coind).PreservesEpimorphisms := Q.parabolicLieCoinduction_preservesEpimorphisms hB l hl h₁
  exact Functor.preservesHomology_of_preservesEpis_and_kernels _

/-- Parabolic coinduction sends injective objects to injective objects. -/
instance : (Coind).PreservesInjectiveObjects := by
  let b := RationalCoinduction.lieCoinductionAdjunction Q.q Q.ambientPair Q.parabolicPair
    Q.ambient_preservesBracket Q.parabolic_adjoint Q.parabolic_inclusion
  letI : Q.parabolicRestriction.PreservesMonomorphisms := by
    constructor
    intro X Y f hf
    letI := hf
    exact mono_of_injective _ (injective_of_mono f)
  exact
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms b

/-- Coinduction followed by the derived compact-finite functor agrees with
deriving their composite on the category of parabolic joint modules. -/
def parabolicZuckermanCoinduction_rightDerivedIso
    (hB : AlgebraicPointsSeparate B) (l : WithConv (B →ₗ[ℂ] ℂ))
    (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1) (n : ℕ) :
    letI := enoughInjectives Q.parabolic_preservesBracket
    (Q.parabolicZuckermanCoinduction).rightDerived n ≅
      (Coind) ⋙ zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
        Q.restriction.toCoalgHom.toLinearMap n := by
  letI := enoughInjectives Q.parabolic_preservesBracket
  letI := enoughInjectives Q.ambient_preservesBracket
  let a := restrictCompactZuckermanAdjunction Q.compactPairRestriction P.preservesBracket
  letI : (Γ).IsRightAdjoint := a.isRightAdjoint
  letI : (Γ).Additive := a.right_adjoint_additive
  letI : (Coind).PreservesHomology := Q.parabolicLieCoinduction_preservesHomology hB l hl h₁
  let F := Q.parabolicZuckermanCoinduction
  exact (Functor.rightUnitor (F.rightDerived n)).symm ≪≫
    RightDerived.projectionIso F (𝟭 _) (Coind) (Functor.rightUnitor F) n

/-- For every degree, normalized right cohomological induction can be
computed by an injective resolution of the normalized parabolic coefficient. -/
def rightCohomologicalInductionIso_parabolicRightDerived
    (hB : AlgebraicPointsSeparate B) (l : WithConv (B →ₗ[ℂ] ℂ))
    (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1)
    (n : ℕ) (Z : (Representations.{u} Q.leviPair)) :
    letI := enoughInjectives Q.parabolic_preservesBracket
    Q.rightCohomologicalInduction n Z ≅
      ((Q.parabolicZuckermanCoinduction).rightDerived n).obj (Q.normalizedParabolic Z) :=
  ((Q.parabolicZuckermanCoinduction_rightDerivedIso hB l hl h₁ n).app
    (Q.normalizedParabolic Z)).symm

set_option backward.isDefEq.respectTransparency false in
private def parabolicZuckermanHomIso (X : Representations.{u} P.pairCoordinates) :
    Q.parabolicZuckermanCoinduction ⋙ (linearCoyoneda ℂ _).obj (Opposite.op X) ≅
      (linearCoyoneda ℂ _).obj (Opposite.op (Q.parabolicRestriction.obj ((Res).obj X))) := by
  let a := restrictCompactZuckermanAdjunction Q.compactPairRestriction P.preservesBracket
  let b := RationalCoinduction.lieCoinductionAdjunction Q.q Q.ambientPair Q.parabolicPair
    Q.ambient_preservesBracket Q.parabolic_adjoint Q.parabolic_inclusion
  let d := a.comp b
  let e (Y : (Representations.{u} Q.parabolicPair)) :
      (X ⟶ Q.parabolicZuckermanCoinduction.obj Y) ≃ₗ[ℂ]
        (Q.parabolicRestriction.obj ((Res).obj X) ⟶ Y) :=
    { toEquiv := (d.homEquiv X Y).symm
      map_add' := by
        intro f g
        change (d.homEquiv X Y).symm (f + g) =
          (d.homEquiv X Y).symm f + (d.homEquiv X Y).symm g
        simp only [Adjunction.homEquiv_counit, Functor.map_add, Preadditive.add_comp]
      map_smul' := by
        intro z f
        change (d.homEquiv X Y).symm (z • f) = z • (d.homEquiv X Y).symm f
        have h : ((Res) ⋙ Q.parabolicRestriction).map (z • f) =
            z • ((Res) ⋙ Q.parabolicRestriction).map f := hom_ext rfl
        simp only [Adjunction.homEquiv_counit, h, Linear.smul_comp] }
  refine NatIso.ofComponents (fun Y ↦ (e Y).toModuleIso) ?_
  intro Y Y' g
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  exact d.homEquiv_naturality_right_symm f g

/-- Maps from a projective ambient joint module into the actual normalized
right induction are parabolic Ext classes with the normalized coefficient. -/
def rightCohomologicalInduction_projectiveHomIsoParabolicExt
    [HasExt.{u} (Representations.{u} Q.parabolicPair)] (hB : AlgebraicPointsSeparate B) (l : WithConv (B →ₗ[ℂ] ℂ))
    (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1)
    (X : Representations.{u} P.pairCoordinates) [Projective X] (n : ℕ) (Z : (Representations.{u} Q.leviPair)) :
    ModuleCat.of ℂ (X ⟶ Q.rightCohomologicalInduction n Z) ≅
      ModuleCat.of ℂ (Abelian.Ext (Q.parabolicRestriction.obj ((Res).obj X))
        (Q.normalizedParabolic Z) n) := by
  letI := enoughInjectives Q.parabolic_preservesBracket
  let a := restrictCompactZuckermanAdjunction Q.compactPairRestriction P.preservesBracket
  let b := RationalCoinduction.lieCoinductionAdjunction Q.q Q.ambientPair Q.parabolicPair
    Q.ambient_preservesBracket Q.parabolic_adjoint Q.parabolic_inclusion
  letI : (Coind).Additive := b.right_adjoint_additive
  letI : (Γ).Additive := a.right_adjoint_additive
  let F := (linearCoyoneda ℂ _).obj (Opposite.op X)
  letI : F.PreservesHomology := projective_linearCoyoneda_preservesHomology X
  let I := CategoryTheory.InjectiveResolution.of (Q.normalizedParabolic Z)
  let e := Q.rightCohomologicalInductionIso_parabolicRightDerived hB l hl h₁ n Z ≪≫
    I.isoRightDerivedObj (Q.parabolicZuckermanCoinduction) n
  exact homologyComparisonIso I.cocomplex n e (Q.parabolicZuckermanHomIso X) ≪≫
    injectiveHomologyIsoExt I (Q.parabolicRestriction.obj ((Res).obj X)) n

/-- A nonzero selected quotient gives a nonzero parabolic Ext class
after lifting a projective presentation through its selected source. -/
theorem exists_nonzero_parabolicExt_of_selected_quotient
    [HasExt.{u} (Representations.{u} Q.parabolicPair)] (hB : AlgebraicPointsSeparate B) (l : WithConv (B →ₗ[ℂ] ℂ))
    (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1)
    {J W X : Representations.{u} P.pairCoordinates} [Projective J]
    (n : ℕ) (Z : (Representations.{u} Q.leviPair)) (i : W ⟶ Q.rightCohomologicalInduction n Z)
    (hi : Function.Injective (linearMap i))
    (p : W ⟶ X) (hp : Function.Surjective (linearMap p))
    (a : J ⟶ X) (ha : a ≠ 0) :
    ∃ c : Abelian.Ext (Q.parabolicRestriction.obj ((Res).obj J)) (Q.normalizedParabolic Z) n,
      c ≠ 0 := by
  letI := epi_of_surjective p hp
  letI := mono_of_injective i hi
  obtain ⟨b, hb⟩ := Projective.factors a p
  have hn : b ≫ i ≠ 0 := by
    intro h
    have h₀ : b = 0 := (cancel_mono i).mp (by simpa only [zero_comp] using h)
    apply ha
    rw [← hb, h₀, zero_comp]
  let e := Q.rightCohomologicalInduction_projectiveHomIsoParabolicExt hB l hl h₁ J n Z
  refine ⟨e.hom (b ≫ i), fun h ↦ hn ?_⟩
  have hh := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e.hom_inv_id) (b ≫ i)
  change e.inv (e.hom (b ≫ i)) = b ≫ i at hh
  rw [h, map_zero] at hh
  exact hh.symm

end ClassicalFPP.ProperThetaStableParabolic
