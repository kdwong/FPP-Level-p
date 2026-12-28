import ClassicalFPP.ParabolicNormalizedTopCohomology
import ClassicalFPP.RightCohomologicalRelativeMultiplicity
import ClassicalFPP.ZuckermanRelativeCounitHomotopy
import ClassicalFPP.HomologyComparisonCycles

noncomputable section

set_option quotPrecheck false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

open CategoryTheory CategoryTheory.Limits WithConv LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule ClassicalFPP.LieCochain
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)

local notation "K" => P.compactLiePair hC
local notation "M" => Q.compactLieAtLeviGroup hC
local notation "L" => Q.leviPair
local notation "s" => ComplexShape.up ℕ
local notation "ResK" => restrictLieFunctor P.k.incl
  (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)
local notation "ResM" => restrictLieFunctor P.k.incl
  (Q.compactLieAtLeviGroup_inclusion hC) (Q.compactLieAtLeviGroup_adjoint hC)
local notation "Coind" => Q.lieCoinductionFunctor
local notation "r" => Q.compactLiePairRestriction hC
local notation "Γ" => zuckermanFunctor (Q := Q.ambientPair) P.preservesBracket
  Q.restriction.toCoalgHom.toLinearMap
local notation "Γc" => zuckermanFunctor (Q := M) (P.compactLiePair_preservesBracket hC)
  Q.restriction.toCoalgHom.toLinearMap
local notation "α" => restrictCompactZuckermanAdjunction Q.compactPairRestriction P.preservesBracket
local notation "αc" => restrictCompactZuckermanAdjunction (r) (P.compactLiePair_preservesBracket hC)

private theorem restrictParabolicCoinduced_preservesHomology : (ResM).PreservesHomology :=
  RationalInduction.restrictLie_preservesHomology P.k Q.ambientPair (M)
    Q.ambient_preservesBracket (Q.compactLieAtLeviGroup_adjoint hC)
    (Q.compactLieAtLeviGroup_inclusion hC) Q.ambient_adjoint_differential

private theorem restrictParabolicCoinduced_preservesInjectiveObjects :
    (ResM).PreservesInjectiveObjects :=
  RationalInduction.restrictLie_preservesInjectiveObjects P.k Q.ambientPair (M)
    Q.ambient_preservesBracket (Q.compactLieAtLeviGroup_adjoint hC)
    (Q.compactLieAtLeviGroup_inclusion hC) Q.ambient_adjoint_differential

/-- The termwise compact comparison over the ambient and compact Lie algebras. -/
def parabolicResolvingCompactComparison : (Γ) ⋙ (ResK) ≅ (ResM) ⋙ (Γc) :=
  RationalInduction.zuckermanLieRestrictionIso P.k
    Q.compactPairRestriction (r) rfl hB P.preservesBracket Q.ambient_preservesBracket
    (P.compactLiePair_adjoint hC) (Q.compactLieAtLeviGroup_adjoint hC)
    (P.compactLiePair_inclusion hC) (Q.compactLieAtLeviGroup_inclusion hC)
    P.adjoint_differential Q.ambient_adjoint_differential (P.compactLiePair_preservesBracket hC)

/-- The comparison intertwines the two compact-restriction counits. -/
theorem parabolicResolvingCompactComparison_counit
    (Y : Representations.{u} Q.ambientPair) (y : ((Γ).obj Y).V) :
    linearMap ((αc).counit.app ((ResM).obj Y))
      (linearMap ((Q.parabolicResolvingCompactComparison hC hB).hom.app Y) y) =
      linearMap ((α).counit.app Y) y :=
  RationalInduction.zuckermanLieRestrictionIso_counit P.k
    Q.compactPairRestriction (r) rfl hB P.preservesBracket Q.ambient_preservesBracket
    (P.compactLiePair_adjoint hC) (Q.compactLieAtLeviGroup_adjoint hC)
    (P.compactLiePair_inclusion hC) (Q.compactLieAtLeviGroup_inclusion hC)
    P.adjoint_differential Q.ambient_adjoint_differential
    (P.compactLiePair_preservesBracket hC) Y y

variable (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1)
  (Z : Representations.{u} Q.leviPair)
  (I : CategoryTheory.InjectiveResolution (Q.normalizedParabolic Z))

local notation "U" => (Q.lieCoinductionFunctor.mapHomologicalComplex (s)).obj I.cocomplex
local notation "Y" => (Q.parabolicZuckermanCoinduction.mapHomologicalComplex (s)).obj I.cocomplex
set_option hygiene false in
local notation "V" => (ResM).obj (Q.normalizedCoinduced.{u, u, u} Z)

/-- Coinduce the parabolic resolution and then restrict its Lie algebra.
Both functors preserve exactness and injective objects. -/
def parabolicResolvingCompactResolution : CategoryTheory.InjectiveResolution (V) := by
  letI : (Coind).PreservesHomology := Q.parabolicLieCoinduction_preservesHomology hB l hl h₁
  letI : (ResM).PreservesHomology := Q.restrictParabolicCoinduced_preservesHomology hC
  letI : (ResM).PreservesInjectiveObjects := Q.restrictParabolicCoinduced_preservesInjectiveObjects hC
  exact RightDerived.mapInjectiveResolution (ResM) (RightDerived.mapInjectiveResolution (Coind) I)

local notation "Ic" => Q.parabolicResolvingCompactResolution hC hB l hl h₁ Z I
local notation "Yc" => ((Γc).mapHomologicalComplex (s)).obj (Ic).cocomplex

/-- The compact resolving augmentation is the image of the parabolic
augmentation under coinduction and Lie restriction. -/
theorem parabolicResolvingCompactResolution_ι_zero :
    (Ic).ι.f 0 = (ResM).map ((Coind).map (I.ι.f 0)) := by
  let _ : (Coind).PreservesHomology := Q.parabolicLieCoinduction_preservesHomology hB l hl h₁
  let _ : (ResM).PreservesHomology := Q.restrictParabolicCoinduced_preservesHomology hC
  let _ : (ResM).PreservesInjectiveObjects := Q.restrictParabolicCoinduced_preservesInjectiveObjects hC
  exact (RightDerived.mapInjectiveResolution_ι_zero (ResM)
    (RightDerived.mapInjectiveResolution (Coind) I)).trans
      (congrArg (fun k ↦ (ResM).map k) (RightDerived.mapInjectiveResolution_ι_zero (Coind) I))

/-- Compare the two resolving complexes after restricting to the compact Lie algebra. -/
def parabolicResolvingCompactComplexIso :
    (((ResK).mapHomologicalComplex (s)).obj (Y)) ≅ Yc :=
  (Functor.mapHomologicalComplexCompIso (Q.parabolicResolvingCompactComparison hC hB) (s)).app (U)

/-- This comparison is termwise the ordinary comparison of the two Zuckerman functors. -/
theorem parabolicResolvingCompactComplexIso_hom_f (n : ℕ) :
    (Q.parabolicResolvingCompactComplexIso hC hB l hl h₁ Z I).hom.f n =
      (Q.parabolicResolvingCompactComparison hC hB).hom.app ((U).X n) := rfl

private theorem restrictResolvingCompact_preservesHomology : (ResK).PreservesHomology :=
  RationalInduction.restrictLie_preservesHomology P.k P.pairCoordinates (K)
    P.preservesBracket (P.compactLiePair_adjoint hC)
    (P.compactLiePair_inclusion hC) P.adjoint_differential

set_option backward.isDefEq.respectTransparency false in
/-- For an exact additive functor, a morphism into the image of the cycles
transfers to the cycles of any isomorphic complex, preserving its class. -/
private theorem transfer_resolving_cycle {A D : Type*} [Category* A] [Category* D]
    [Abelian A] [Abelian D] (F : A ⥤ D) [F.Additive] [F.PreservesHomology]
    (J : CochainComplex A ℕ) (J' : CochainComplex D ℕ)
    (e : (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj J ≅ J')
    {T : D} (n : ℕ) (b : T ⟶ F.obj (J.cycles n)) :
    ∃ β : T ⟶ J'.cycles n, β ≫ J'.iCycles n = b ≫ F.map (J.iCycles n) ≫ e.hom.f n ∧
      (b ≫ F.map (J.homologyπ n) ≠ 0 → β ≫ J'.homologyπ n ≠ 0) := by
  let J₀ := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj J
  let u := (J.sc n).mapCyclesIso F
  let a := (J.sc n).mapHomologyIso F
  have hi : u.hom ≫ F.map (J.iCycles n) = J₀.iCycles n := by
    convert ShortComplex.mapCyclesIso_hom_iCycles (J.sc n) F using 1 <;> rfl
  have hp : F.map (J.homologyπ n) ≫ a.inv = u.inv ≫ J₀.homologyπ n := by
    convert HomologyComparison.map_homology_cycles_inv (J.sc n) F using 1 <;> rfl
  let β := b ≫ u.inv ≫ HomologicalComplex.cyclesMap e.hom n
  refine ⟨β, ?_, ?_⟩
  · have h : u.inv ≫ J₀.iCycles n = F.map (J.iCycles n) := by
      rw [← hi, Iso.inv_hom_id_assoc]
    dsimp only [β]
    rw [Category.assoc, Category.assoc, HomologicalComplex.cyclesMap_i, reassoc_of% h]
  · let a' := HomologicalComplex.homologyMapIso e n
    have he : β ≫ J'.homologyπ n = (b ≫ F.map (J.homologyπ n)) ≫ (a.symm ≪≫ a').hom := by
      dsimp only [β, Iso.trans_hom, Iso.symm_hom]
      rw [Category.assoc, Category.assoc, ← HomologicalComplex.homologyπ_naturality,
        Category.assoc, reassoc_of% hp]
      rfl
    intro hb hz
    apply hb
    apply (cancel_mono (a.symm ≪≫ a').hom).mp
    rw [← he, hz, zero_comp]

/-- In a complex computing an object through the isomorphism `a`, the class
`f` has a representing cycle `β` satisfying `p` and is nonzero whenever `H` holds. -/
abbrev HasResolvingRepresentative {D : Type*} [Category* D] [Abelian D]
    {T E : D} (J : CochainComplex D ℕ) (n : ℕ) (a : E ≅ J.homology n)
    (H : Prop) (p : (T ⟶ J.X n) → Prop) : Prop :=
  ∃ (f : T ⟶ E) (β : T ⟶ J.cycles n),
    β ≫ J.homologyπ n = f ≫ a.hom ∧ (H → f ≠ 0) ∧ p (β ≫ J.iCycles n)

private theorem transfer_resolving_class {A D : Type*} [Category* A] [Category* D]
    [Abelian A] [Abelian D] (F : A ⥤ D) [F.Additive] [F.PreservesHomology]
    (J : CochainComplex A ℕ) (J' : CochainComplex D ℕ)
    (e : (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj J ≅ J')
    {T E : D} (n : ℕ) (b : T ⟶ F.obj (J.cycles n)) (a : E ≅ J'.homology n)
    (p : (T ⟶ J'.X n) → Prop) (hp : p (b ≫ F.map (J.iCycles n) ≫ e.hom.f n)) :
    HasResolvingRepresentative J' n a (b ≫ F.map (J.homologyπ n) ≠ 0) p := by
  have ht := transfer_resolving_cycle F J J' e n b
  obtain ⟨β, hβ, hb⟩ := ht
  let f := (β ≫ J'.homologyπ n) ≫ a.inv
  have hclass : β ≫ J'.homologyπ n = f ≫ a.hom := by simp [f]
  refine ⟨f, β, hclass, ?_, (congrArg p hβ).mpr hp⟩
  intro hne hf
  exact hb hne (hclass.trans ((congrArg (fun k ↦ k ≫ a.hom) hf).trans Limits.zero_comp))

private abbrev resolvingZuckermanIso {A₁ B₁ g₁ : Type u}
    [CommRing A₁] [Bialgebra ℂ A₁] [CommRing B₁] [Bialgebra ℂ B₁]
    [LieRing g₁] [LieAlgebra ℂ g₁]
    {P₁ : GKCoordinates A₁ g₁} [P₁.Presentation] {Q₁ : GKCoordinates B₁ g₁} [Q₁.Presentation]
    (hP₁ : EnvelopingCoaction.PreservesBracket P₁.adjoint)
    (hQ₁ : EnvelopingCoaction.PreservesBracket Q₁.adjoint)
    (φ : A₁ →ₗ[ℂ] B₁) {U₁ : Representations.{u} Q₁}
    (J : CategoryTheory.InjectiveResolution U₁) (n : ℕ) :
    (zuckermanDerived hP₁ hQ₁ φ n).obj U₁ ≅
      (((zuckermanFunctor (Q := Q₁) hP₁ φ).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        J.cocomplex).homology n := by
  letI := Representations.enoughInjectives hQ₁
  exact J.isoRightDerivedObj (zuckermanFunctor (Q := Q₁) hP₁ φ) n

local notation "classIso" => resolvingZuckermanIso (P.compactLiePair_preservesBracket hC)
  (Q.compactLieAtLeviGroup_preservesBracket hC) Q.restriction.toCoalgHom.toLinearMap (Ic)

private theorem restricted_cycle_value
    {T E : Representations.{u} K} {D D' : Representations.{u} P.pairCoordinates}
    (b : T ⟶ (ResK).obj D) (i : D ⟶ D') (e : (ResK).obj D' ⟶ E) (v : T.V) :
    linearMap (b ≫ (ResK).map i ≫ e) v = linearMap e (linearMap i (linearMap b v)) :=
  rfl

/-- A compact morphism into the resolving cycles has the same counit value
when regarded as an ambient cocycle or as a cocycle for the compact Lie algebra.
Its class is nonzero whenever the ambient compact morphism has nonzero class. -/
theorem exists_parabolicResolvingCompactCounitRepresentative
    (T : Representations.{u} K) (n : ℕ) (b : T ⟶ (ResK).obj ((Y).cycles n)) :
    HasResolvingRepresentative (T := T) (Yc) n (classIso n)
      (b ≫ (ResK).map ((Y).homologyπ n) ≠ 0)
      (fun β ↦ ∀ v : T.V,
        linearMap ((αc).counit.app ((Ic).cocomplex.X n)) (linearMap β v) =
        linearMap ((α).counit.app ((U).X n)) (linearMap ((Y).iCycles n) (linearMap b v))) := by
  let _ : (ResK).PreservesHomology := restrictResolvingCompact_preservesHomology (P := P) hC
  let ec := Q.parabolicResolvingCompactComplexIso hC hB l hl h₁ Z I
  refine transfer_resolving_class (ResK) (Y) (Yc) ec n b (classIso n) _ ?_
  intro v
  have hv := restricted_cycle_value (P := P) hC b ((Y).iCycles n) (ec.hom.f n) v
  have he := Q.parabolicResolvingCompactComplexIso_hom_f hC hB l hl h₁ Z I n
  have he' := LinearMap.congr_fun (congrArg linearMap he)
    (linearMap ((Y).iCycles n) (linearMap b v))
  have hc := Q.parabolicResolvingCompactComparison_counit hC hB ((U).X n)
    (linearMap ((Y).iCycles n) (linearMap b v))
  exact (congrArg (linearMap ((αc).counit.app ((Ic).cocomplex.X n))) (hv.trans he')).trans hc

end ClassicalFPP.ProperThetaStableParabolic
