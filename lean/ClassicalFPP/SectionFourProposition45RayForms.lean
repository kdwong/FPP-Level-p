import ClassicalFPP.PrescribedMultiplicityOneQuotients
import Lean.Elab.Tactic.ElabTerm
import Lean.Meta.AppBuilder
import Lean.Meta.Tactic.Assert
import ClassicalFPP.RealPointHermitianPairForm
import ClassicalFPP.CompactDeformationDetection
import ClassicalFPP.FiniteHermitianAdjoint
import ClassicalFPP.ExternalBottomLayerIdentity
import ClassicalFPP.RationalIsotypicExhaustion

import ClassicalFPP.SectionFourProposition45
import ClassicalFPP.SectionFourLemma44Statement
import ClassicalFPP.ExternalSymplecticClassification
import ClassicalFPP.SectionFourProposition45Transfer
import ClassicalFPP.SectionFourReversalTransport
import ClassicalFPP.SectionThreeAlgebraicTemperedSelection
import ClassicalFPP.SectionThreeAlgebraicDeformation
import ClassicalFPP.SectionFourSignCompactRootWeights
import ClassicalFPP.SectionFourSignAlgebraicRankOne
import ClassicalFPP.SectionFourRankOneOrdinaryCompactBasis
import ClassicalFPP.SectionFourOriginalCompactSemisimple
import ClassicalFPP.SectionFourSignRealCompact
import ClassicalFPP.RealPointHermitianAlgebraic
import ClassicalFPP.SectionThreeSelectedQuotientForm
import ClassicalFPP.OrdinaryInductionAffineAction
import ClassicalFPP.OrdinaryCompactFixedFibre
import ClassicalFPP.OrdinaryCompactAffineFamily
import ClassicalFPP.SectionThreeCompactDirection
import ClassicalFPP.OrdinaryOuterAffineAction
import ClassicalFPP.SectionFourOrdinaryRealInducingForm
import ClassicalFPP.OrdinaryInductionStages
import ClassicalFPP.SectionThreeKnappSteinCocycle
import ClassicalFPP.SectionFourMovingRankOneParameters
import ClassicalFPP.SectionFourMovingBlockDirection
import ClassicalFPP.SectionFourTrivialCentrality
import ClassicalFPP.SectionFourSplitFlagCrossings
import ClassicalFPP.SectionFourCentralOrdinaryLowestMultiplicity
import ClassicalFPP.SectionFourCentralOrdinaryFactorPoints
import ClassicalFPP.SectionFourCentralZeroFineClassification
import ClassicalFPP.SectionFourLemma44Planes
import ClassicalFPP.ComoduleHomCongr
import ClassicalFPP.RationalFirstLevelTransport
import ClassicalFPP.OrdinaryCohomologicalComparison
import ClassicalFPP.RationalSemisimple
import ClassicalFPP.CompactRealPoints
import ClassicalFPP.SectionFourOriginalCompactRationality
import ClassicalFPP.SectionFourCentralDualPair

/-! The algebraic intertwining family, its image and the invariant forms
on the selected summand along the moving-sign ray. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open Representation UniversalEnvelopingAlgebra
open MeasureTheory
open AlgebraicGeometry Langlands.AlgebraicGeometry
open scoped TensorProduct ComplexConjugate MonoidAlgebra InnerProductSpace

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option Elab.async false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

namespace MovingSignInstances

scoped instance movingSignSpFinite (n : ℕ) :
    Module.Finite ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Module.Finite.of_injective (LieAlgebra.Symplectic.sp (Fin n) ℝ).incl.toLinearMap
    Subtype.val_injective

scoped instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
scoped instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification
scoped instance movingSignRealModule (V : Type*) [AddCommGroup V] [Module ℂ V] : Module ℝ V :=
  Module.restrictScalars ℝ ℂ V
scoped instance movingSignRealTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

end MovingSignInstances

open scoped MovingSignInstances

abbrev SignDeformationRay := Set.Ici (0 : ℝ)

abbrev signDeformationOrigin : SignDeformationRay :=
  ⟨0, Set.mem_Ici.mpr (le_refl (0 : ℝ))⟩

local notation "v₀" => signDeformationOrigin

variable {n : ℕ}
local notation "Pₙ" rank => CartanPair.pairCoordinates (originalSymplecticCartanPair rank)
local notation "A₀ₙ" rank => compactSymplecticCoordinateAlgebra rank
local notation "Aₙ" rank => ℂ ⊗[ℝ] (A₀ₙ rank)

abbrev signPointRestriction {K C V : Type*} [Monoid K] [CommRing C]
    [HopfAlgebra ℂ C] [AddCommGroup V] [Module ℂ V]
    (κ : K →* WithConv (C →ₐ[ℂ] ℂ)) (c : TauCeti.Comodule ℂ C V) :
    Representation ℂ K V :=
  (pointRepresentation c).comp κ

def signPointComoduleMorphism {K C U V : Type*} [Monoid K] [CommRing C]
    [HopfAlgebra ℂ C] [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (κ : K →* WithConv (C →ₐ[ℂ] ℂ)) (c : TauCeti.Comodule ℂ C U)
    (d : TauCeti.Comodule ℂ C V)
    (f : let _ := c; let _ := d; TauCeti.Comodule.Hom ℂ C U V) :
    (signPointRestriction κ c).IntertwiningMap (signPointRestriction κ d) := by
  let _ := c
  let _ := d
  exact f.toLinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (fun k u ↦ (atPoint_natural (κ k).ofConv f.toLinearMap f.map_coact u).symm)

abbrev signMultiplicity (τ : CompactType (A₀ₙ n)) (X : Representations.{0} (Pₙ n)) :=
  (pointRepresentation τ.action).IntertwiningMap (pointRepresentation X.coaction)

private def signPointMorphism {X Y : Representations.{0} (Pₙ n)} (f : X ⟶ Y) :
    (pointRepresentation X.coaction).IntertwiningMap (pointRepresentation Y.coaction) :=
  ⟨Representations.linearMap f, fun p ↦ LinearMap.ext fun x ↦
    (atPoint_natural p.ofConv (Representations.linearMap f)
      (Representations.morphism_intertwines f).2.symm x).symm⟩

def signMultiplicityMap (τ : CompactType (A₀ₙ n))
    {X Y : Representations.{0} (Pₙ n)} (f : X ⟶ Y) :
    signMultiplicity τ X →ₗ[ℂ] signMultiplicity τ Y :=
  Representation.IntertwiningMap.llcomp (pointRepresentation τ.action) _ _ (signPointMorphism f)

def signMultiplicityEquiv (τ : CompactType (A₀ₙ n)) {X Z : Representations.{0} (Pₙ n)}
    (d : X.V ≃ₗ[ℂ] Z.V)
    (hd : d.toLinearMap.rTensor (Aₙ n) ∘ₗ X.coact = Z.coact ∘ₗ d.toLinearMap) :
    signMultiplicity τ X ≃ₗ[ℂ] signMultiplicity τ Z := by
  letI := τ.action
  letI := X.coaction
  letI := Z.coaction
  let ex := pointHomEquiv (compactCoordinateAlgebraicPointsSeparate n) τ.action X.coaction
  let ez := pointHomEquiv (compactCoordinateAlgebraicPointsSeparate n) τ.action Z.coaction
  exact ex.symm.trans ((linearEquivComoduleHomCongr (LinearEquiv.refl ℂ _) d
    (by simp) hd).trans ez)

/-- The regular compact maps of the sorted gallery. The complementary
operator is an ordered product of the indicated local factors. -/
structure MovingSignCompactFactorization
    (S T : SignDeformationRay → Representations.{0} (Pₙ n))
    (long : ∀ v, S v ⟶ T v) (τ : CompactType (A₀ₙ n)) where
  length : ℕ
  source : Type
  spaces : Fin (length + 1) → Type
  [sourceGroup : AddCommGroup source]
  [sourceModule : Module ℂ source]
  [spaceGroup : ∀ i, AddCommGroup (spaces i)]
  [spaceModule : ∀ i, Module ℂ (spaces i)]
  sortSource : ∀ v, signMultiplicity τ (S v) ≃ₗ[ℂ] source
  sortTarget : ∀ v, signMultiplicity τ (T v) ≃ₗ[ℂ] spaces (Fin.last length)
  fixedOperator : source →ₗ[ℂ] spaces 0
  factors : ∀ (v : SignDeformationRay) (i : Fin length), spaces i.castSucc →ₗ[ℂ] spaces i.succ
  localInjective : ∀ v i, Function.Injective (factors v i)
  composition : ∀ v,
    (sortTarget v).toLinearMap.comp
      (Representation.IntertwiningMap.llcomp (pointRepresentation τ.action) _ _
        (signPointMorphism (long v))) =
      (SectionThree.multiplicityFactorProduct length (factors v)).comp
        (fixedOperator.comp (sortSource v).toLinearMap)

attribute [instance] MovingSignCompactFactorization.sourceGroup MovingSignCompactFactorization.sourceModule
  MovingSignCompactFactorization.spaceGroup MovingSignCompactFactorization.spaceModule

/-- The selected ordinary modules, normalized long morphisms, and
quotients used on the moving-sign ray. The equality at zero specifies
the original quotient map on the full inducing module. The sorted
factorization is retained on the actual lowest and detecting multiplicity spaces. -/
structure MovingSignRayIntertwiners
    (S T : SignDeformationRay → Representations.{0} (Pₙ n)) (Y : Representations.{0} (Pₙ n))
    (q₀ : S v₀ ⟶ Y) (δ τ : CompactType (A₀ₙ n)) where
  selectedSource : SignDeformationRay → Representations.{0} (Pₙ n)
  selectedTarget : SignDeformationRay → Representations.{0} (Pₙ n)
  projection : ∀ v, S v ⟶ selectedSource v
  inclusion : ∀ v, selectedSource v ⟶ S v
  split : ∀ v, inclusion v ≫ projection v = 𝟙 (selectedSource v)
  targetInclusion : ∀ v, selectedTarget v ⟶ T v
  targetInclusion_injective : ∀ v, Function.Injective (Representations.linearMap (targetInclusion v))
  long : ∀ v, selectedSource v ⟶ selectedTarget v
  imageIrreducible : ∀ v, (Representations.intertwinerImage (long v)).IsIrreducible
  imageAdmissible : ∀ v, HasFiniteMultiplicities (Representations.intertwinerImage (long v)).coaction
  imageLowest : ∀ v, δ.Occurs (Representations.intertwinerImage (long v)).coaction
  initial : Representations.intertwinerImage (long v₀) ≅ Y
  initialMap : projection v₀ ≫ Representations.intertwinerToImage (long v₀) ≫ initial.hom = q₀
  lowestFactorization : MovingSignCompactFactorization selectedSource selectedTarget long δ
  detectingFactorization : MovingSignCompactFactorization selectedSource selectedTarget long τ

namespace MovingSignRayIntertwiners

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S T : SignDeformationRay → Representations.{0} (Pₙ n)} {Y : Representations.{0} (Pₙ n)}
  {q₀ : S v₀ ⟶ Y} {δ τ : CompactType (A₀ₙ n)} (D : MovingSignRayIntertwiners S T Y q₀ δ τ)

/-- The quotient morphism defined on the whole induced module. -/
def quotient (v : SignDeformationRay) : S v ⟶ Representations.intertwinerImage (D.long v) :=
  D.projection v ≫ Representations.intertwinerToImage (D.long v)

/-- The selected long morphism extended by zero on the other summands. -/
def fullLong (v : SignDeformationRay) : S v ⟶ T v :=
  D.projection v ≫ D.long v ≫ D.targetInclusion v

private theorem splitLinear (v : SignDeformationRay) :
    (Representations.linearMap (D.projection v)).comp (Representations.linearMap (D.inclusion v)) =
      LinearMap.id := by
  rw [← Representations.linearMap_comp, D.split, Representations.linearMap_id]

theorem quotient_surjective (v : SignDeformationRay) :
    Function.Surjective (Representations.linearMap (D.quotient v)) := by
  intro y
  obtain ⟨u, hu⟩ := Representations.intertwinerToImage_surjective (D.long v) y
  refine ⟨Representations.linearMap (D.inclusion v) u, ?_⟩
  have he : Representations.linearMap (D.projection v) (Representations.linearMap (D.inclusion v) u) = u :=
    LinearMap.congr_fun (D.splitLinear v) u
  simpa only [quotient, Representations.linearMap_comp, LinearMap.comp_apply, he] using hu

include D in
/-- The lowest compact multiplicity of the selected tempered summand
is one. Splitting gives the upper bound from the full induction, and
the occurrence in the irreducible image gives the lower bound. -/
theorem selectedLowestMultiplicity (v : SignDeformationRay)
    (hm : letI := δ.action; letI := (S v).coaction
      Module.finrank ℂ (TauCeti.Comodule.Hom ℂ (Aₙ n) (Fin δ.dim → ℂ) (S v).V) = 1) :
    letI := δ.action
    letI := (D.selectedSource v).coaction
    Module.finrank ℂ (TauCeti.Comodule.Hom ℂ (Aₙ n) (Fin δ.dim → ℂ) (D.selectedSource v).V) = 1 := by
  letI := δ.action
  letI := (S v).coaction
  letI := (D.selectedSource v).coaction
  letI := (Representations.intertwinerImage (D.long v)).coaction
  let F := TauCeti.Comodule.Hom ℂ (Aₙ n) (Fin δ.dim → ℂ) (D.selectedSource v).V
  let E := TauCeti.Comodule.Hom ℂ (Aₙ n) (Fin δ.dim → ℂ) (S v).V
  letI : AddCommGroup F := Module.addCommMonoidToAddCommGroup ℂ
  letI : AddCommGroup E := Module.addCommMonoidToAddCommGroup ℂ
  let i : F →ₗ[ℂ] E := RationalComodule.postcompose
    (Representations.toComoduleHom (Representations.morphism_intertwines (D.inclusion v)))
  let p : E →ₗ[ℂ] F := RationalComodule.postcompose
    (Representations.toComoduleHom (Representations.morphism_intertwines (D.projection v)))
  have hi : Function.Injective i := by
    apply Function.LeftInverse.injective (g := p)
    intro a
    apply TauCeti.Comodule.Hom.ext
    intro x
    exact LinearMap.congr_fun (D.splitLinear v) (a x)
  obtain ⟨b, hb⟩ := D.imageLowest v
  let q := Representations.intertwinerToImage (D.long v)
  let u := Representations.toComoduleHom (Representations.morphism_intertwines q)
  obtain ⟨a, ha⟩ := RationalComodule.postcompose_surjective (originalCompact_isLinearlyReductive n)
    u (Representations.intertwinerToImage_surjective (D.long v)) b
  have ha₀ : a ≠ 0 := by
    intro h
    have hb₀ : b = 0 := by simpa only [h, map_zero] using ha.symm
    exact hb (congrArg (fun f ↦ f.toLinearMap) hb₀)
  have hia : i a ≠ 0 := by
    intro h
    exact ha₀ (hi (h.trans (map_zero i).symm))
  apply (finrank_eq_one_iff_of_nonzero' a ha₀).mpr
  intro f
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (i a) hia).mp hm (i f)
  exact ⟨c, hi ((map_smul i c a).trans hc)⟩

theorem fullLong_ker (v : SignDeformationRay) :
    (Representations.linearMap (D.fullLong v)).ker = (Representations.linearMap (D.quotient v)).ker := by
  have hinj := LinearMap.ker_eq_bot.mpr (D.targetInclusion_injective v)
  rw [fullLong, ← Category.assoc, Representations.linearMap_comp,
    LinearMap.ker_comp_of_ker_eq_bot _ hinj]
  simp only [quotient, Representations.linearMap_comp, LinearMap.ker_comp,
    Representations.ker_intertwinerToImage]

private theorem initialLinear_ker : (Representations.linearMap D.initial.hom).ker = ⊥ :=
  LinearMap.ker_eq_bot.mpr (Representations.forgetLinear.mapIso D.initial).toLinearEquiv.injective

/-- At zero the long operator on the full ordinary source has exactly
the kernel of the prescribed quotient. -/
theorem fullLong_ker_at_zero :
    (Representations.linearMap (D.fullLong v₀)).ker = (Representations.linearMap q₀).ker := by
  have he : D.quotient v₀ ≫ D.initial.hom = q₀ := by
    rw [quotient, Category.assoc]
    exact D.initialMap
  calc
    _ = (Representations.linearMap (D.quotient v₀)).ker := D.fullLong_ker v₀
    _ = (Representations.linearMap (D.quotient v₀ ≫ D.initial.hom)).ker := by
      rw [Representations.linearMap_comp, LinearMap.ker_comp_of_ker_eq_bot _ D.initialLinear_ker]
    _ = _ := congrArg (fun f : S v₀ ⟶ Y ↦ (Representations.linearMap f).ker) he

/-- On the selected source the long operator has the kernel of the
restriction of the same prescribed quotient. -/
theorem long_ker_at_zero :
    (Representations.linearMap (D.long v₀)).ker =
      (Representations.linearMap (D.inclusion v₀ ≫ q₀)).ker := by
  have he : D.inclusion v₀ ≫ q₀ = Representations.intertwinerToImage (D.long v₀) ≫ D.initial.hom := by
    calc
      _ = D.inclusion v₀ ≫ (D.projection v₀ ≫
          Representations.intertwinerToImage (D.long v₀) ≫ D.initial.hom) :=
        congrArg (fun f : S v₀ ⟶ Y ↦ D.inclusion v₀ ≫ f) D.initialMap.symm
      _ = _ := by rw [← Category.assoc, D.split, Category.id_comp]
  rw [he, Representations.linearMap_comp, LinearMap.ker_comp_of_ker_eq_bot _ D.initialLinear_ker,
    Representations.ker_intertwinerToImage]

end MovingSignRayIntertwiners

set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

private local instance movingSignFlat (n : ℕ) : Module.Flat ℂ (Aₙ n) :=
  @Module.Flat.of_free ℂ (Aₙ n) _ _ _ (Module.Free.of_divisionRing ℂ (Aₙ n))

/-- Identify the selected algebraic image at zero with the quotient
from Lemma 4.4 by the multiplicity-one lowest compact type. -/
theorem movingSign_initialImageIso {X X' T' Y : Representations.{0} (Pₙ n)}
    (i : X' ⟶ X) (p : X ⟶ X') (hsplit : i ≫ p = 𝟙 X')
    (a : X' ⟶ T') (q : X ⟶ Y) (hq : Function.Surjective (Representations.linearMap q))
    (hY : Y.IsIrreducible) (hA : (Representations.intertwinerImage a).IsIrreducible)
    (δ : CompactType (A₀ₙ n)) (hδY : δ.Occurs Y.coaction)
    (hδA : δ.Occurs (Representations.intertwinerImage a).coaction)
    (hm : letI := δ.action; letI := X.coaction
      Module.finrank ℂ (TauCeti.Comodule.Hom ℂ (Aₙ n) (Fin δ.dim → ℂ) X.V) = 1) :
    ∃ e : Representations.intertwinerImage a ≅ Y,
      p ≫ Representations.intertwinerToImage a ≫ e.hom = q := by
  have hp : Function.Surjective (Representations.linearMap p) := by
    intro x
    exact ⟨Representations.linearMap i x, LinearMap.congr_fun (congrArg Representations.linearMap hsplit) x⟩
  let f := p ≫ Representations.intertwinerToImage a
  have hf : Function.Surjective (Representations.linearMap f) :=
    (Representations.intertwinerToImage_surjective a).comp hp
  obtain ⟨e, he⟩ := Representations.exists_iso_of_irreducible_quotients_of_compact_multiplicity_one
    f q hf hq hA hY (originalCompact_isLinearlyReductive n) δ.action hδA hδY hm
  exact ⟨e, by simpa only [f, Category.assoc] using he⟩

/-- The selected Langlands image of the normalized algebraic long
operator in the two actual ordinary inductions. -/
structure MovingSignSelectedLong
    (S T : SignDeformationRay → Representations.{0} (Pₙ n)) (δ : CompactType (A₀ₙ n)) where
  source : SignDeformationRay → Representations.{0} (Pₙ n)
  target : SignDeformationRay → Representations.{0} (Pₙ n)
  projection : ∀ v, S v ⟶ source v
  inclusion : ∀ v, source v ⟶ S v
  split : ∀ v, inclusion v ≫ projection v = 𝟙 (source v)
  targetInclusion : ∀ v, target v ⟶ T v
  targetInclusion_injective : ∀ v, Function.Injective (Representations.linearMap (targetInclusion v))
  long : ∀ v, source v ⟶ target v
  irreducible : ∀ v, (Representations.intertwinerImage (long v)).IsIrreducible
  admissible : ∀ v, HasFiniteMultiplicities (Representations.intertwinerImage (long v)).coaction
  lowest : ∀ v, δ.Occurs (Representations.intertwinerImage (long v)).coaction

/-- The same summand of the finite tempered decomposition contains the
lowest type at every parameter, because its compact restriction is fixed.
The selection uses the actual prescribed quotient at zero. -/
theorem movingSign_temperedSummand_fixed
    {I : Type} [Fintype I] (U : SignDeformationRay → I → Representations.{0} (Pₙ n))
    (b : ∀ v, Bicone (U v)) (hb : (b v₀).IsBilimit)
    {Y : Representations.{0} (Pₙ n)} (q : (b v₀).pt ⟶ Y)
    (hq : Function.Surjective (Representations.linearMap q)) (hY : Y.IsIrreducible)
    (δ : CompactType (A₀ₙ n)) (hδ : δ.Occurs Y.coaction)
    (hm : letI := δ.action; letI := (b v₀).pt.coaction
      Module.finrank ℂ (TauCeti.Comodule.Hom ℂ (Aₙ n) (Fin δ.dim → ℂ) (b v₀).pt.V) = 1)
    (hcompact : ∀ v i, δ.Occurs (U v i).coaction ↔ δ.Occurs (U v₀ i).coaction) :
    ∃ i : I, (∀ v, δ.Occurs (U v i).coaction) ∧
      (∀ v j, δ.Occurs (U v j).coaction → j = i) ∧
      (b v₀).π i ≫ ((b v₀).ι i ≫ q) = q := by
  obtain ⟨i, hi, huniq, _, hq₀⟩ := Representations.prescribedQuotient_selects_summand (b v₀) hb q hq hY
    (originalCompact_isLinearlyReductive n) δ hδ hm
  exact ⟨i, fun v ↦ (hcompact v i).mpr hi, fun v j hj ↦ huniq j ((hcompact v j).mp hj), hq₀⟩

/-- Restrict the source of the actual long morphism to the chosen
tempered summand. Its target is the full opposite induction. -/
def MovingSignSelectedLong.of_temperedSummand
    {I : Type} [Fintype I] {S T : SignDeformationRay → Representations.{0} (Pₙ n)}
    (U : SignDeformationRay → I → Representations.{0} (Pₙ n))
    (b : ∀ v, Bicone (U v)) (e : ∀ v, S v ≅ (b v).pt)
    (longOperator : ∀ v, (b v).pt ⟶ T v) (i : I) (δ : CompactType (A₀ₙ n))
    (hImage : ∀ v, let a := (b v).ι i ≫ longOperator v
      (Representations.intertwinerImage a).IsIrreducible ∧
      HasFiniteMultiplicities (Representations.intertwinerImage a).coaction ∧
      δ.Occurs (Representations.intertwinerImage a).coaction) : MovingSignSelectedLong S T δ where
  source v := U v i
  target := T
  projection v := (e v).hom ≫ (b v).π i
  inclusion v := (b v).ι i ≫ (e v).inv
  split v := by simp
  targetInclusion v := 𝟙 (T v)
  targetInclusion_injective v := fun _ _ e ↦ e
  long v := (b v).ι i ≫ longOperator v
  irreducible v := (hImage v).1
  admissible v := (hImage v).2.1
  lowest v := (hImage v).2.2

/-- The prescribed irreducible quotient determines the selected source
summand. The compact identification fixes its lowest type along the ray.
The Langlands image hypotheses concern the operator on each standard
summand, before any selection is made. -/
theorem movingSign_select_positive_long
    {S T : SignDeformationRay → Representations.{0} (Pₙ n)} {Y : Representations.{0} (Pₙ n)}
    (q : S v₀ ⟶ Y)
    (hY : Y.IsIrreducible) (δ : CompactType (A₀ₙ n))
    (hδ : (originalNativeCompactWeightData n).IsLowest Y.coaction δ)
    {d : ℕ} (U : SignDeformationRay → Fin d → Representations.{0} (Pₙ n))
    (b : ∀ v, Bicone (U v)) (e : ∀ v, S v ≅ (b v).pt)
    (hb : ∃ i, Function.Surjective (Representations.linearMap ((b v₀).ι i ≫ (e v₀).inv ≫ q)))
    (a : ∀ v, S v ⟶ T v)
    (hc : ∀ v k, letI := (U v₀ k).coaction; letI := (U v k).coaction
      ∃ u : TauCeti.Comodule.Hom ℂ (Aₙ n) (U v₀ k).V (U v k).V, Function.Bijective u)
    (hL : ∀ v k, SectionThree.PositiveLanglandsImage (originalNativeCompactWeightData n)
      ((b v).ι k ≫ (e v).inv ≫ a v)) :
    ∃ i : Fin d, ∀ v, let g := (b v).ι i ≫ (e v).inv ≫ a v
      (Representations.intertwinerImage g).IsIrreducible ∧
      HasFiniteMultiplicities (Representations.intertwinerImage g).coaction ∧
      δ.Occurs (Representations.intertwinerImage g).coaction := by
  obtain ⟨i, hpi⟩ := hb
  have h₀ := (hL v₀ i).sourceLowest_of_quotient _ hpi hY
    (originalCompact_isLinearlyReductive n) δ hδ
  refine ⟨i, fun v ↦ ?_⟩
  obtain ⟨u, hu⟩ := hc v i
  have h := (isLowest_iff_of_bijectiveRationalHom (originalNativeCompactWeightData n)
    (U v₀ i).coaction (U v i).coaction u hu δ).mp h₀
  exact ⟨(hL v i).irreducible, (hL v i).admissible, (hL v i).retainsLowest δ h⟩

/-- The compact factorization for the long operator on a specified
tempered summand. -/
abbrev MovingSignCompactGallery
    {S T : SignDeformationRay → Representations.{0} (Pₙ n)} {δ : CompactType (A₀ₙ n)}
    (D : MovingSignSelectedLong S T δ) (τ : CompactType (A₀ₙ n)) :=
  MovingSignCompactFactorization D.source D.target D.long τ

/-- On the chosen compact multiplicity, specialize the forward cocycle
between the intermediate and opposite parabolics. The two sorting maps
are isomorphisms by the regular inverse equations. The operator through
the moving Levi has the fixed compact matrix `B`. -/
def MovingSignCompactGallery.of_forwardCocycle
    {S T : SignDeformationRay → Representations.{0} (Pₙ n)} {δ τ : CompactType (A₀ₙ n)}
    (D : MovingSignSelectedLong S T δ) (l : ℕ) (U : Type) (V : Fin (l + 1) → Type)
    [AddCommGroup U] [Module ℂ U] [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (R : ∀ v, signMultiplicity τ (D.source v) →ₗ[ℂ] U)
    (Rinv : ∀ v, U →ₗ[ℂ] signMultiplicity τ (D.source v))
    (R' : ∀ v, signMultiplicity τ (D.target v) →ₗ[ℂ] V (Fin.last l))
    (R'inv : ∀ v, V (Fin.last l) →ₗ[ℂ] signMultiplicity τ (D.target v))
    (hR : ∀ v, (Rinv v).comp (R v) = LinearMap.id ∧ (R v).comp (Rinv v) = LinearMap.id)
    (hR' : ∀ v, (R'inv v).comp (R' v) = LinearMap.id ∧ (R' v).comp (R'inv v) = LinearMap.id)
    (B : U →ₗ[ℂ] V 0)
    (C : ∀ (v : SignDeformationRay) (i j : Fin (l + 1)), i ≤ j → V i →ₗ[ℂ] V j)
    (hId : ∀ v i, C v i i le_rfl = LinearMap.id)
    (hComp : ∀ v i j k (hij : i ≤ j) (hjk : j ≤ k),
      C v i k (hij.trans hjk) = (C v j k hjk).comp (C v i j hij))
    (hLocal : ∀ v (i : Fin l), Function.Injective (C v i.castSucc i.succ (Nat.le_succ i.val)))
    (hLong : ∀ v, (R' v).comp
      (Representation.IntertwiningMap.llcomp (pointRepresentation τ.action) _ _
        (signPointMorphism (D.long v))) =
      (C v 0 (Fin.last l) (Fin.zero_le _)).comp (B.comp (R v))) :
    MovingSignCompactGallery D τ where
  length := l
  source := U
  spaces := V
  sortSource v := LinearEquiv.ofLinearMap (R v) (Rinv v) (hR v).2 (hR v).1
  sortTarget v := LinearEquiv.ofLinearMap (R' v) (R'inv v) (hR' v).2 (hR' v).1
  fixedOperator := B
  factors v i := C v i.castSucc i.succ (Nat.le_succ i.val)
  localInjective := hLocal
  composition v := by
    rw [SectionThree.multiplicityFactorProduct_eq_of_forward_cocycle l (C v) (hId v) (hComp v)]
    exact hLong v

set_option maxHeartbeats 2900000 in
/-- Apply the algebraic Knapp–Stein composition law to the parabolics
after the intermediate flag. Each compact multiplicity is identified
with its value at zero. The preceding factor is the fixed morphism
obtained by inducing from the Levi of the moving grading. The source
inclusion allows the complementary factors to act on full inductions. -/
def MovingSignCompactGallery.of_algebraicCocycle
    {S T : SignDeformationRay → Representations.{0} (Pₙ n)} {δ τ : CompactType (A₀ₙ n)}
    (D : MovingSignSelectedLong S T δ)
    {I : Type} {X : SignDeformationRay → I → Representations.{0} (Pₙ n)}
    (F : AlgebraicKnappSteinFamily X) (l : ℕ) (p : Fin (l + 1) → I)
    (q : I) (hFirst : ∀ v, F.regular v q (p 0))
    (hForward : ∀ v (i j : Fin (l + 1)), i ≤ j → F.regular v (p i) (p j))
    (hLong : ∀ v, F.regular v q (p (Fin.last l)))
    (e : ∀ v, D.source v ⟶ X v q)
    (f : ∀ v, D.target v ≅ X v (p (Fin.last l)))
    (hA : ∀ v, D.long v ≫ (f v).hom =
      e v ≫ F.operator v q (p (Fin.last l)) (hLong v))
    (sq : ∀ v, signMultiplicity τ (D.source v) ≃ₗ[ℂ] signMultiplicity τ (D.source v₀))
    (sp : ∀ v i, signMultiplicity τ (X v (p i)) ≃ₗ[ℂ] signMultiplicity τ (X v₀ (p i)))
    (hB : ∀ v,
      (sp v 0).toLinearMap.comp
        (signMultiplicityMap τ
          (e v ≫ F.operator v q (p 0) (hFirst v))) =
      (signMultiplicityMap τ
        (e v₀ ≫ F.operator v₀ q (p 0) (hFirst v₀))).comp (sq v).toLinearMap)
    (hWall : ∀ v (i : Fin l), Function.Injective
      (signMultiplicityMap τ
        (F.operator v (p i.castSucc) (p i.succ) (hForward v _ _ (Nat.le_succ i.val))))) :
    MovingSignCompactGallery D τ := by
  let m {Y Z : Representations.{0} (Pₙ n)} (a : Y ⟶ Z) :=
    signMultiplicityMap τ a
  have hm {Y Z W : Representations.{0} (Pₙ n)} (a : Y ⟶ Z) (b : Z ⟶ W) :
      m (a ≫ b) = (m b).comp (m a) := by
    ext g x
    rfl
  have hmid (Y : Representations.{0} (Pₙ n)) : m (𝟙 Y) = LinearMap.id := by
    ext u x
    rfl
  let r (v : SignDeformationRay) := (sq v).toLinearMap
  let s (v : SignDeformationRay) := (sp v (Fin.last l)).toLinearMap.comp (m (f v).hom)
  let C (v : SignDeformationRay) (i j : Fin (l + 1)) (hij : i ≤ j) :=
    (sp v j).toLinearMap.comp
      ((m (F.operator v (p i) (p j) (hForward v i j hij))).comp (sp v i).symm.toLinearMap)
  refine MovingSignCompactGallery.of_forwardCocycle D l (signMultiplicity τ (D.source v₀))
    (fun i ↦ signMultiplicity τ (X v₀ (p i))) r
    (fun v ↦ (sq v).symm.toLinearMap) s
    (fun v ↦ (m (f v).inv).comp (sp v (Fin.last l)).symm.toLinearMap)
    ?_ ?_ (m (e v₀ ≫ F.operator v₀ q (p 0) (hFirst v₀))) C ?_ ?_ ?_ ?_
  · intro v
    exact ⟨LinearMap.ext (sq v).symm_apply_apply, LinearMap.ext (sq v).apply_symm_apply⟩
  · intro v
    constructor <;> apply LinearMap.ext <;> intro x
    · change m (f v).inv ((sp v _).symm (sp v _ (m (f v).hom x))) = x
      rw [LinearEquiv.symm_apply_apply, ← LinearMap.comp_apply, ← hm, (f v).hom_inv_id, hmid]
      rfl
    · change sp v _ (m (f v).hom (m (f v).inv ((sp v _).symm x))) = x
      rw [← LinearMap.comp_apply, ← hm, (f v).inv_hom_id, hmid]
      exact (sp v _).apply_symm_apply x
  · intro v i
    have he : F.operator v (p i) (p i) (hForward v i i le_rfl) = 𝟙 (X v (p i)) :=
      F.identity v (p i)
    ext x
    simp [C, he, hmid]
  · intro v i j k hij hjk
    have he := F.cocycle v (p i) (p j) (p k)
      (hForward v i j hij) (hForward v j k hjk) (hForward v i k (hij.trans hjk))
    ext x
    simp [C, he, hm]
  · intro v i
    exact (sp v i.succ).injective.comp ((hWall v i).comp (sp v i.castSucc).symm.injective)
  · intro v
    have he := congrArg m (hA v)
    rw [hm, hm] at he
    have hC := F.cocycle v q (p 0) (p (Fin.last l))
      (hFirst v) (hForward v 0 (Fin.last l) (Fin.zero_le _)) (hLong v)
    apply LinearMap.ext
    intro x
    have hBx := LinearMap.congr_fun (hB v) x
    have hAx := LinearMap.congr_fun he x
    change m (f v).hom (m (D.long v) x) =
      m (F.operator v q (p (Fin.last l)) (hLong v)) (m (e v) x) at hAx
    change sp v (Fin.last l) (m (f v).hom (m (D.long v) x)) =
      sp v (Fin.last l) (m (F.operator v (p 0) (p (Fin.last l)) _)
        ((sp v 0).symm (m (e v₀ ≫ F.operator v₀ q (p 0) (hFirst v₀)) (sq v x))))
    change sp v 0 (m (e v ≫ F.operator v q (p 0) (hFirst v)) x) =
      m (e v₀ ≫ F.operator v₀ q (p 0) (hFirst v₀)) (sq v x) at hBx
    rw [hm, LinearMap.comp_apply] at hBx
    let first := F.operator v q (p 0) (hFirst v)
    let last := F.operator v (p 0) (p (Fin.last l)) (hForward v 0 (Fin.last l) (Fin.zero_le _))
    have hCx : m (F.operator v q (p (Fin.last l)) (hLong v)) (m (e v) x) =
        m last (m first (m (e v) x)) :=
      (congrArg (fun A ↦ m A (m (e v) x)) hC).trans
        (LinearMap.congr_fun (hm first last) (m (e v) x))
    have hFixed := (congrArg (fun z ↦ (sp v 0).symm z) hBx).symm.trans
      ((sp v 0).symm_apply_apply _)
    exact congrArg (fun z ↦ sp v (Fin.last l) z)
      (hAx.trans (hCx.trans (congrArg (fun z ↦ m last z) hFixed.symm)))

/-- Retain the given tempered summand, its two split maps and the long
operator. Only the isomorphism of the initial image with the prescribed
quotient requires a choice. -/
def MovingSignSelectedLong.rayIntertwiners
    {S T : SignDeformationRay → Representations.{0} (Pₙ n)} {Y : Representations.{0} (Pₙ n)}
    {q : S v₀ ⟶ Y} {δ τ : CompactType (A₀ₙ n)} (D : MovingSignSelectedLong S T δ)
    (Gδ : MovingSignCompactGallery D δ) (Gτ : MovingSignCompactGallery D τ)
    (hq : Function.Surjective (Representations.linearMap q))
    (hY : Y.IsIrreducible) (hδY : δ.Occurs Y.coaction)
    (hm : letI := δ.action; letI := (S v₀).coaction
      Module.finrank ℂ (TauCeti.Comodule.Hom ℂ (Aₙ n) (Fin δ.dim → ℂ) (S v₀).V) = 1) :
    MovingSignRayIntertwiners S T Y q δ τ := by
  let h := movingSign_initialImageIso (D.inclusion v₀) (D.projection v₀) (D.split v₀)
    (D.long v₀) q hq hY (D.irreducible v₀) δ hδY (D.lowest v₀) hm
  exact {
    selectedSource := D.source
    selectedTarget := D.target
    projection := D.projection
    inclusion := D.inclusion
    split := D.split
    targetInclusion := D.targetInclusion
    targetInclusion_injective := D.targetInclusion_injective
    long := D.long
    imageIrreducible := D.irreducible
    imageAdmissible := D.admissible
    imageLowest := D.lowest
    initial := h.choose
    initialMap := h.choose_spec
    lowestFactorization := Gδ
    detectingFactorization := Gτ }

/-- The Langlands image at zero is identified by the prescribed
surjection. Injectivity of the complementary operator follows from
injectivity of the successive local factors. -/
theorem MovingSignSelectedLong.exists_rayIntertwiners
    {S T : SignDeformationRay → Representations.{0} (Pₙ n)} {Y : Representations.{0} (Pₙ n)}
    {q : S v₀ ⟶ Y} {δ τ : CompactType (A₀ₙ n)} (D : MovingSignSelectedLong S T δ)
    (Gδ : MovingSignCompactGallery D δ) (Gτ : MovingSignCompactGallery D τ)
    (hq : Function.Surjective (Representations.linearMap q))
    (hY : Y.IsIrreducible) (hδY : δ.Occurs Y.coaction)
    (hm : letI := δ.action; letI := (S v₀).coaction
      Module.finrank ℂ (TauCeti.Comodule.Hom ℂ (Aₙ n) (Fin δ.dim → ℂ) (S v₀).V) = 1) :
    Nonempty (MovingSignRayIntertwiners S T Y q δ τ) := by
  exact ⟨D.rayIntertwiners (q := q) Gδ Gτ hq hY hδY hm⟩

namespace MovingSignRayIntertwiners

variable {S T : SignDeformationRay → Representations.{0} (Pₙ n)} {Y : Representations.{0} (Pₙ n)}
  {q₀ : S v₀ ⟶ Y} {δ τ : CompactType (A₀ₙ n)} (D : MovingSignRayIntertwiners S T Y q₀ δ τ)

set_option maxHeartbeats 4900000 in
/-- The normalization of the opposite-induction pairing on the actual
selected quotient. At zero, `initialMap` identifies this quotient
morphism with the one prescribed in Lemma 4.4. -/
theorem normalizedQuotientForm {K : Type*} [Group K] (v : SignDeformationRay)
    (ε : K →* WithConv ((Aₙ n) →ₐ[ℂ] ℂ))
    (hε : SeparatingPointFamily (fun k ↦ (ε k).ofConv))
    (p : (Fin δ.dim → ℂ) →ₗ⋆[ℂ] (Fin δ.dim → ℂ) →ₗ[ℂ] ℂ)
    (hp : p.IsSymm) (hpos : ∀ x ≠ 0, 0 < (p x x).re)
    (hpinv : ∀ k x y, p ((pointRepresentation δ.action).comp ε k x)
      ((pointRepresentation δ.action).comp ε k y) = p x y)
    (B : (T v).V →ₗ⋆[ℂ] (S v).V →ₗ[ℂ] ℂ) (hB : B.SeparatingLeft)
    (H₀ : (S v).V →ₗ⋆[ℂ] (S v).V →ₗ[ℂ] ℂ) (hH₀ : H₀.IsSymm)
    (hHpos : ∀ x ≠ 0, 0 < (H₀ x x).re)
    (E : Representation.Equiv ((pointRepresentation (S v).coaction).comp ε)
      ((pointRepresentation (T v).coaction).comp ε)) (hE : ∀ x y, B (E x) y = H₀ x y)
    (hBK : ∀ k y x, B ((pointRepresentation (T v).coaction).comp ε k y)
      ((pointRepresentation (S v).coaction).comp ε k x) = B y x)
    (hBL : ∀ (a : LieAlgebra.Symplectic.sp (Fin n) ℝ) y x,
      B ((T v).action (1 ⊗ₜ[ℝ] a) y) x + B y ((S v).action (1 ⊗ₜ[ℝ] a) x) = 0)
    [Representation.IsIrreducible ((pointRepresentation δ.action).comp ε)]
    [Representation.IsSemisimpleRepresentation ((pointRepresentation (S v).coaction).comp ε)]
    (hm : Module.finrank ℂ ((signPointRestriction ε δ.action).IntertwiningMap
      (signPointRestriction ε (S v).coaction)) = 1) :
    let Q := Representations.intertwinerImage (D.long v)
    let U := isotypic ((pointRepresentation δ.action).comp ε)
      ((pointRepresentation (S v).coaction).comp ε)
    ∃ H : Q.V →ₗ⋆[ℂ] Q.V →ₗ[ℂ] ℂ,
      IsInvariantHermitianForm ((pointRepresentation Q.coaction).comp ε) (realLieAction Q.action) H ∧
      H.Nondegenerate ∧
      (∀ x ∈ isotypic ((pointRepresentation δ.action).comp ε)
        ((pointRepresentation Q.coaction).comp ε), x ≠ 0 → 0 < (H x x).re) ∧
      (∀ x y : U,
        H (Representations.linearMap (D.quotient v) x) (Representations.linearMap (D.quotient v) y) = H₀ x y) ∧
      ∃ c : ℂ, c ≠ 0 ∧ ∀ x y : (S v).V,
        H (Representations.linearMap (D.quotient v) x) (Representations.linearMap (D.quotient v) y) =
          B (Representations.linearMap (c • D.fullLong v) x) y := by
  let Q := Representations.intertwinerImage (D.long v)
  let lowestRep := signPointRestriction ε δ.action
  let ρ := signPointRestriction ε (S v).coaction
  let η := signPointRestriction ε Q.coaction
  let q := Representations.restrictMorphism ε (D.quotient v)
  have hsurj : Function.Surjective q := D.quotient_surjective v
  letI := δ.action
  letI := Q.coaction
  obtain ⟨f, hf⟩ := D.imageLowest v
  let e := restrictionHomEquiv ε hε δ.action Q.coaction
  have hf' : e f ≠ 0 := by
    intro h
    have hf₀ : f = 0 := e.injective (h.trans e.map_zero.symm)
    exact hf (congrArg (fun u ↦ u.toLinearMap) hf₀)
  letI : IsSemisimpleModule ℂ[K] ρ.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp inferInstance
  have hLift (f : lowestRep.IntertwiningMap η) :
      ∃ i : lowestRep.IntertwiningMap ρ, q.comp i = f := by
    obtain ⟨j, hj⟩ := IsSemisimpleModule.lifting_property
      (Representation.IntertwiningMap.equivLinearMapAsModule _ _ q) hsurj
      (Representation.IntertwiningMap.equivLinearMapAsModule _ _ f)
    exact ⟨(Representation.IntertwiningMap.equivLinearMapAsModule _ _).symm j,
      Representation.IntertwiningMap.ext (LinearMap.ext fun u ↦ LinearMap.congr_fun hj u)⟩
  obtain ⟨i, hi⟩ := hLift (e f)
  obtain ⟨u, hu⟩ : ∃ u, e f u ≠ 0 := by
    by_contra h
    push_neg at h
    exact hf' (Representation.IntertwiningMap.ext (LinearMap.ext h))
  let x : isotypic lowestRep ρ := ⟨i u, ⟨i ⊗ₜ[ℂ] u, rfl⟩⟩
  have hx : q x ≠ 0 := by
    change q (i u) ≠ 0
    rw [show q (i u) = e f u from DFunLike.congr_fun hi u]
    exact hu
  have hA : Representations.linearMap (D.fullLong v) x ≠ 0 := by
    intro hz
    apply hx
    exact LinearMap.mem_ker.mp (D.fullLong_ker v ▸ LinearMap.mem_ker.mpr hz)
  obtain ⟨H, hH, hnd, hnorm, hpull⟩ :=
    SectionThree.prescribedQuotientForm_of_algebraic_lowest_normalization
      ε (D.fullLong v) (D.quotient v) hsurj (D.fullLong_ker v) lowestRep p hp hpos hpinv B hB H₀ hH₀ E hE
      (SectionThree.isSimpleModule_of_irreducible_pair Q ε hε (D.imageIrreducible v))
      (fun k Z y ↦ Q.atPoint_action (ε k).ofConv Z y) hBK hBL hm ⟨x, hA⟩
  have hIsoLift (t : lowestRep.IntertwiningMap η ⊗[ℂ] (Fin δ.dim → ℂ)) :
      ∃ y : isotypic lowestRep ρ, q y = multiplicityEvaluation lowestRep η t := by
    induction t using TensorProduct.induction_on with
    | zero =>
      refine ⟨0, ?_⟩
      exact (map_zero q).trans (map_zero (multiplicityEvaluation lowestRep η)).symm
    | tmul f u =>
      obtain ⟨j, hj⟩ := hLift f
      exact ⟨⟨j u, ⟨j ⊗ₜ[ℂ] u, rfl⟩⟩, DFunLike.congr_fun hj u⟩
    | add t₁ t₂ h₁ h₂ =>
      obtain ⟨y₁, hy₁⟩ := h₁
      obtain ⟨y₂, hy₂⟩ := h₂
      exact ⟨y₁ + y₂, by simpa only [Submodule.coe_add, map_add, hy₁, hy₂]⟩
  refine ⟨H, hH, hnd, ?_, hnorm, hpull⟩
  rintro z ⟨t, rfl⟩ hz
  obtain ⟨y, hy⟩ := hIsoLift t
  have hy₀ : (y : (S v).V) ≠ 0 := by
    intro h
    have hzero : q y = 0 :=
      (congrArg (fun x : (S v).V ↦ q x) h).trans (map_zero q)
    exact hz (hy.symm.trans hzero)
  have hpositive : 0 < (H (q y) (q y)).re :=
    lt_of_lt_of_eq (hHpos y hy₀) (congrArg Complex.re (hnorm y y).symm)
  exact lt_of_lt_of_eq hpositive (congrArg (fun z : Q.V ↦ (H z z).re) hy)

end MovingSignRayIntertwiners

/-- The rank of the intermediate map gives the same detecting dimension
at every parameter of the selected ray. The image is the actual
algebraic image, including at the initial parameter. -/
theorem MovingSignRayIntertwiners.detectingDimension
    {S T : SignDeformationRay → Representations.{0} (Pₙ n)} {Y : Representations.{0} (Pₙ n)}
    {q₀ : S v₀ ⟶ Y} {δ τ : CompactType (A₀ₙ n)} (D : MovingSignRayIntertwiners S T Y q₀ δ τ) :
    ∃ d : ℕ, ∀ v,
      FiniteDimensional ℂ (τ.isotypic (Representations.intertwinerImage (D.long v)).coaction) ∧
      Module.finrank ℂ (τ.isotypic (Representations.intertwinerImage (D.long v)).coaction) = d := by
  letI : Nontrivial (Fin τ.dim → ℂ) := τ.simple.1
  letI : Representation.IsIrreducible (pointRepresentation τ.action) :=
    pointRepresentation_irreducible (compactCoordinateAlgebraicPointsSeparate n) τ.action τ.simple.2
  let G := D.detectingFactorization
  refine ⟨Module.finrank ℂ G.fixedOperator.range * Module.finrank ℂ (Fin τ.dim → ℂ), fun v ↦ ?_⟩
  let Q := Representations.intertwinerImage (D.long v)
  letI := Q.coaction
  letI := τ.action
  letI : AddCommGroup (TauCeti.Comodule.Hom ℂ (Aₙ n) (Fin τ.dim → ℂ) Q.V) :=
    Module.addCommMonoidToAddCommGroup ℂ
  letI : FiniteDimensional ℂ (TauCeti.Comodule.Hom ℂ (Aₙ n) (Fin τ.dim → ℂ) Q.V) :=
    D.imageAdmissible v τ.dim τ.action τ.simple
  letI : FiniteDimensional ℂ (signMultiplicity τ Q) := Module.Finite.equiv
    (pointHomEquiv (compactCoordinateAlgebraicPointsSeparate n) τ.action Q.coaction)
  letI : Representation.IsSemisimpleRepresentation (pointRepresentation (D.selectedSource v).coaction) :=
    pointRepresentation_semisimple (compactCoordinateAlgebraicPointsSeparate n)
      (originalCompact_isLinearlyReductive n) (D.selectedSource v).coaction
  let κ : WithConv ((Aₙ n) →ₐ[ℂ] ℂ) →* WithConv ((Aₙ n) →ₐ[ℂ] ℂ) := MonoidHom.id _
  let a := signPointMorphism (D.long v)
  let e := Representations.intertwinerImageRestrictEquiv
    (K := WithConv ((Aₙ n) →ₐ[ℂ] ℂ)) κ (D.long v)
  have hdim := selected_detecting_dimension_of_sorted_factorization_of_imageFinite
    (K := WithConv ((Aₙ n) →ₐ[ℂ] ℂ))
    (pointRepresentation τ.action) (pointRepresentation (Representations.intertwinerImage (D.long v)).coaction)
    (Representation.IntertwiningMap.llcomp (pointRepresentation τ.action) _ _ a)
    G.fixedOperator (SectionThree.multiplicityFactorProduct G.length (G.factors v))
    (G.sortSource v) (G.sortTarget v) (selectedImageMultiplicityEquiv (pointRepresentation τ.action) a e)
    (G.composition v) (SectionThree.multiplicityFactorProduct_injective G.length _ (G.localInjective v)).injOn
  have hiso := compactType_isotypic_eq_point_isotypic κ
    (fun a b hab ↦ compactCoordinateAlgebraicPointsSeparate n a b (fun p ↦ hab (WithConv.toConv p)))
    τ (Representations.intertwinerImage (D.long v)).coaction
  rw [hiso]
  exact hdim

/-- Invariance on the real Lie algebra and the separating real compact
points gives an invariant form on the algebraic pair. -/
private def movingSignPairForm (Y : Representations.{0} (Pₙ n))
    (H : Y.V →ₗ⋆[ℂ] Y.V →ₗ[ℂ] ℂ)
    (hH : IsInvariantHermitianForm ((pointRepresentation Y.coaction).comp (complexPointHom (A₀ₙ n)))
      (realLieAction Y.action) H) : Y.InvariantHermitianForm (originalSymplecticPairConjugation n) := by
  refine ⟨H, hH.1, ?_, ?_⟩
  · intro x v w
    change H (Y.action x v) w = H v (-Y.action (realLieConjugation _ x) w)
    induction x using TensorProduct.induction_on with
    | zero =>
      have hY (z : Y.V) : Y.action 0 z = 0 :=
        DFunLike.congr_fun Y.action.map_zero z
      have hw : Y.action (realLieConjugation _ (0 : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ)) w = 0 :=
        (congrArg (fun x ↦ Y.action x w) (map_zero (realLieConjugation (LieAlgebra.Symplectic.sp (Fin n) ℝ)))).trans (hY w)
      exact (congrArg (fun z ↦ H z w) (hY v)).trans
        ((DFunLike.congr_fun (map_zero H) w).trans
          ((congrArg (H v) ((congrArg Neg.neg hw).trans neg_zero)).trans (map_zero (H v))).symm)
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, neg_add, hx, hy]
    | tmul z X =>
      have hr : H (Y.action ((1 : ℂ) ⊗ₜ[ℝ] X) v) w =
          H v (-Y.action ((1 : ℂ) ⊗ₜ[ℝ] X) w) := by
        have h := hH.2.2 X v w
        change H (Y.action ((1 : ℂ) ⊗ₜ[ℝ] X) v) w +
          H v (Y.action ((1 : ℂ) ⊗ₜ[ℝ] X) w) = 0 at h
        simpa only [map_neg] using eq_neg_of_add_eq_zero_left h
      have hz (c : ℂ) : c ⊗ₜ[ℝ] X = c • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
        simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      change H (Y.action (z ⊗ₜ[ℝ] X) v) w =
        H v (-Y.action ((starRingEnd ℂ) z ⊗ₜ[ℝ] X) w)
      rw [hz z, hz ((starRingEnd ℂ) z)]
      simp only [map_smul, LinearMap.smul_apply, map_smulₛₗ, hr, map_neg, smul_neg]
  · intro p v w
    change H (atPoint ((CoordinateConjugation.complexification (A₀ₙ n)).point p).ofConv Y.coaction v)
      (atPoint p.ofConv Y.coaction w) = H v w
    apply hermitian_at_complexPoints_of_realPoints Y.coaction H
      (compactOriginalRealPoints_separating n) _ (compactCoordinateAlgebraicPointsSeparate n)
    intro k x y
    exact hH.2.1 (WithConv.toConv k) x y

open scoped CategoryTheory.MonObj in
set_option maxHeartbeats 2900000 in
/-- On an admissible module the invariant form identifies each compact
isotypic space with its Hermitian dual. These spaces exhaust the
restricted dual. The isomorphism represents the given form. -/
private theorem movingSign_hermitianDualIso (Q : Representations.{0} (Pₙ n))
    (H : Q.InvariantHermitianForm (originalSymplecticPairConjugation n))
    (hH : H.toForm.Nondegenerate) (hadm : HasFiniteMultiplicities Q.coaction) :
    let hB := compactCoordinateAlgebraicPointsSeparate n
    let hP := (originalSymplecticCartanPair n).preservesBracket
    ∃ e : Q ≅ Representations.restrictedHermitianDual Q (originalSymplecticPairConjugation n) hB hP,
      e.hom = H.toDualMorphism hB hP := by
  classical
  let conjugation := originalSymplecticPairConjugation n
  let hB := compactCoordinateAlgebraicPointsSeparate n
  let hP := (originalSymplecticCartanPair n).preservesBracket
  let D := Representations.restrictedHermitianDual Q conjugation hB hP
  let f : Q ⟶ D := H.toDualMorphism hB hP
  let ev := Representations.restrictedHermitianEvaluation Q conjugation hB hP
  have hinj : Function.Injective (Representations.linearMap f) :=
    Representations.formToRestrictedHermitianDual_injective Q conjugation hB hP H.toForm
      H.lieInvariant H.compactInvariant hH
  let K := points ℝ (Spec (CommRingCat.of (A₀ₙ n))) ℝ
  letI : TopologicalSpace K := realPointsTopology (Spec (CommRingCat.of (A₀ₙ n)))
  letI : T2Space K := realPoints_t2Space (Spec (CommRingCat.of (A₀ₙ n)))
  letI : IsTopologicalGroup K :=
    realPoints_isTopologicalGroup (G := Spec (CommRingCat.of (A₀ₙ n)))
  letI : CompactSpace K := compactSpace_originalCompactRealPoints n
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  let κ := CompactRealPoints.pointHom (A₀ₙ n)
  let φ := (Spec.mapMulEquiv (R := ℝ) (S := (A₀ₙ n)) (T := ℝ)).symm
  have hκ : SeparatingPointFamily (fun k ↦ (κ k).ofConv) :=
    fun a b h ↦ compactOriginalRealPoints_separating n a b (fun k ↦ by
      have hk := h (φ.symm (WithConv.toConv k))
      change complexPoint (A₀ₙ n) (φ (φ.symm (WithConv.toConv k))).ofConv a =
        complexPoint (A₀ₙ n) (φ (φ.symm (WithConv.toConv k))).ofConv b at hk
      simpa only [MulEquiv.apply_symm_apply] using hk)
  have hreal (k : K) : conjugation.coordinate.point (κ k) = κ k :=
    complexificationConjugation_fixed_realPoint (φ k).ofConv
  let ρ := signPointRestriction κ Q.coaction
  letI : Representation.IsSemisimpleRepresentation ρ :=
    restriction_semisimple κ hκ (originalCompact_isLinearlyReductive n) Q.coaction
  have hHinv (k : K) (v w : Q.V) : H.toForm (ρ k v) (ρ k w) = H.toForm v w := by
    change H.toForm (atPoint (κ k).ofConv Q.coaction v)
      (atPoint (κ k).ofConv Q.coaction w) = H.toForm v w
    have h := H.compactInvariant (κ k) v w
    rw [hreal k] at h
    exact h
  have hsurj : Function.Surjective (Representations.linearMap f) := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← CompactType.iSup_isotypic_eq_top D.coaction (originalCompact_isLinearlyReductive n)]
    refine iSup_le fun τ ↦ ?_
    letI := τ.action
    letI := D.coaction
    unfold CompactType.isotypic
    refine iSup_le fun g ↦ ?_
    rintro _ ⟨u, rfl⟩
    let σ := signPointRestriction κ τ.action
    letI : Representation.IsIrreducible σ := restriction_irreducible κ hκ τ.action τ.simple
    let U := isotypic σ ρ
    letI : FiniteDimensional ℂ U := by
      change FiniteDimensional ℂ (isotypic σ ρ)
      rw [← compactType_isotypic_eq_point_isotypic κ hκ τ Q.coaction]
      exact τ.isotypic_finite Q.coaction hB hadm
    obtain ⟨C, hC⟩ := exists_isCompl (isotypicSubrepresentation σ ρ)
    have htop : U ⊔ C.toSubmodule = ⊤ := congrArg Subrepresentation.toSubmodule hC.sup_eq_top
    let j := restrictionHomEquiv κ hκ τ.action D.coaction g
    let b : Q.V →ₗ⋆[ℂ] (Fin τ.dim → ℂ) →ₗ[ℂ] ℂ := (ev.comp g.toLinearMap).flip
    have hb (k : K) (x : Q.V) (y : Fin τ.dim → ℂ) : b (ρ k x) (σ k y) = b x y := by
      change ev (j (σ k y)) (ρ k x) = ev (j y) x
      rw [j.isIntertwining]
      change ev (atPoint (κ k).ofConv D.coaction (j y)) (ρ k x) = _
      have hk : conjugation.coordinate.point ((κ k)⁻¹) = κ k⁻¹ := by
        rw [← map_inv, hreal]
      rw [Representations.restrictedHermitianDual_atPoint Q conjugation hB hP]
      calc
        _ = ev (j y) (ρ k⁻¹ (ρ k x)) :=
          congrArg (fun z : WithConv ((Aₙ n) →ₐ[ℂ] ℂ) ↦
            ev (j y) (atPoint z.ofConv Q.coaction (ρ k x))) hk
        _ = _ := by
          rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    obtain ⟨p, hp, hpinv, hpos⟩ := exists_positive_invariant_form_of_compactPoints κ
      (CompactRealPoints.continuous_evaluation (A₀ₙ n)) τ.action
    have hU := isotypic_nondegenerate_of_positive_reference σ ρ p hp hpos hpinv
      H.toForm hH H.hermitian hHinv
    let E := Fin τ.dim → ℂ
    letI core : InnerProductSpace.Core ℂ E := positiveHermitianCore p hp hpos
    letI normed : NormedAddCommGroup E := core.toNormedAddCommGroup
    letI : @InnerProductSpace ℂ E _ normed.toSeminormedAddCommGroup :=
      InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ E)
    let r := pairingIntertwiner ρ σ hpinv b hb
    have hRiesz (x : Q.V) (y : Fin τ.dim → ℂ) : p (r x) y = b x y :=
      pairingIntertwiner_eval ρ σ hpinv b hb x y
    let ιC : C.toRepresentation.IntertwiningMap ρ := ⟨C.toSubmodule.subtype, fun _ ↦ rfl⟩
    have hz := intertwiner_eq_zero_of_disjoint_isotypic σ ρ C hC.disjoint.symm (r.comp ιC)
    obtain ⟨a, ha⟩ := exists_finiteHermitianAdjoint (H.toForm.domRestrict₁₂ U U) hU.2 p
      (r.toLinearMap.comp U.subtype)
    refine ⟨(a u : Q.V), Representations.restrictedHermitianEvaluation_injective Q conjugation hB hP ?_⟩
    apply LinearMap.ext
    intro v
    change ev (Representations.linearMap (H.toDualMorphism hB hP) (a u)) v = ev (g u) v
    rw [H.toDualMorphism_evaluation]
    change H.toForm v (a u : Q.V) = b v u
    have hv : v ∈ U ⊔ C.toSubmodule := htop ▸ Submodule.mem_top
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hv
    have hHy : H.toForm y (a u : Q.V) = 0 :=
      disjoint_isotypic_pairing_zero σ ρ p hp hpos hpinv H.toForm hHinv C hC.disjoint.symm
        ⟨y, hy⟩ (a u) (a u).property
    have hry : r y = 0 := DFunLike.congr_fun hz ⟨y, hy⟩
    have hby : b y u = 0 := by rw [← hRiesz, hry, map_zero, LinearMap.zero_apply]
    have he : H.toForm x (a u : Q.V) = p (r x) u := ha ⟨x, hx⟩ u
    simpa only [map_add, LinearMap.add_apply, hHy, hby, add_zero] using he.trans (hRiesz x u)
  exact ⟨Representations.isoOfBijective f ⟨hinj, hsurj⟩, rfl⟩

/-- The compact and real Lie invariance furnished by the deformation
argument give an invariant form on the original algebraic quotient,
with the same positive and negative vectors. -/
theorem movingSignResidualSigns_of_realPointForm (Y : Representations.{0} (Pₙ n))
    (δ τ : CompactType (A₀ₙ n)) (H : Y.V →ₗ⋆[ℂ] Y.V →ₗ[ℂ] ℂ)
    (hH : IsInvariantHermitianForm ((pointRepresentation Y.coaction).comp (complexPointHom (A₀ₙ n)))
      (realLieAction Y.action) H) (hne : H.Nondegenerate)
    (hδ : ∃ u : isotypic ((pointRepresentation δ.action).comp (complexPointHom (A₀ₙ n)))
        ((pointRepresentation Y.coaction).comp (complexPointHom (A₀ₙ n))), 0 < (H u u).re)
    (hτ : ∃ v : isotypic ((pointRepresentation τ.action).comp (complexPointHom (A₀ₙ n)))
        ((pointRepresentation Y.coaction).comp (complexPointHom (A₀ₙ n))), (H v v).re < 0) :
    MovingSignResidualSigns Y δ τ := by
  let F := movingSignPairForm Y H hH
  have hε : SeparatingPointFamily (fun k ↦ (complexPointHom (A₀ₙ n) k).ofConv) :=
    fun a b h ↦ compactOriginalRealPoints_separating n a b (fun k ↦ h (WithConv.toConv k))
  rw [← compactType_isotypic_eq_point_isotypic (complexPointHom (A₀ₙ n)) hε δ Y.coaction] at hδ
  rw [← compactType_isotypic_eq_point_isotypic (complexPointHom (A₀ₙ n)) hε τ Y.coaction] at hτ
  exact ⟨F, hne, hδ, hτ⟩

/-- Transport the two signs from the algebraic image at zero to the
quotient specified by Lemma 4.4. -/
theorem MovingSignRayIntertwiners.residualSigns_of_initialImage
    {S T : SignDeformationRay → Representations.{0} (Pₙ n)} {Y : Representations.{0} (Pₙ n)}
    {q₀ : S v₀ ⟶ Y} {δ τ : CompactType (A₀ₙ n)} (D : MovingSignRayIntertwiners S T Y q₀ δ τ)
    (h : MovingSignResidualSigns (Representations.intertwinerImage (D.long v₀)) δ τ) :
    MovingSignResidualSigns Y δ τ := by
  obtain ⟨F, hF, ⟨u, hu⟩, ⟨w, hw⟩⟩ := h
  let Q := Representations.intertwinerImage (D.long v₀)
  let e := Representations.toComoduleHom (Representations.morphism_intertwines D.initial.hom)
  let u' : δ.isotypic Y.coaction := ⟨e u,
    rationalCompactType_isotypic_map_le Q.coaction Y.coaction e δ ⟨u, u.property, rfl⟩⟩
  let w' : τ.isotypic Y.coaction := ⟨e w,
    rationalCompactType_isotypic_map_le Q.coaction Y.coaction e τ ⟨w, w.property, rfl⟩⟩
  have hi (x : Q.V) : Representations.linearMap D.initial.inv (e x) = x :=
    LinearMap.congr_fun (congrArg Representations.linearMap D.initial.hom_inv_id) x
  refine ⟨F.pullback D.initial.inv, invariantForm_pullback_pairIso_nondegenerate D.initial.symm F hF,
    ⟨u', ?_⟩, ⟨w', ?_⟩⟩
  · change 0 < (F.toForm (Representations.linearMap D.initial.inv (e u))
        (Representations.linearMap D.initial.inv (e u))).re
    simpa only [hi] using hu
  · change (F.toForm (Representations.linearMap D.initial.inv (e w))
        (Representations.linearMap D.initial.inv (e w))).re < 0
    simpa only [hi] using hw

section Deformation

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "Kᵣ" => WithConv ((A₀ₙ n) →ₐ[ℝ] ℝ)
local notation "ε" => complexPointHom (A₀ₙ n)
local notation "gᵣ" => LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "g" => ℂ ⊗[ℝ] gᵣ
local notation "krep" X => signPointRestriction ε (Representations.coaction X)
local notation "rrep" δ => signPointRestriction ε (CompactType.action δ)

set_option maxHeartbeats 2000000 in
/-- Theorem 3.12 on the selected subrepresentation of the fixed
compact realization. The quotient maps are the restrictions of the
selected projections followed by the long operators onto their images. -/
theorem MovingSignRayIntertwiners.residualSigns_of_affineAction
    {S T : SignDeformationRay → Representations.{0} (Pₙ n)} {Y : Representations.{0} (Pₙ n)}
    {q₀ : S v₀ ⟶ Y} {δ τ : CompactType (A₀ₙ n)} (D : MovingSignRayIntertwiners S T Y q₀ δ τ)
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : Representation ℂ Kᵣ V) [IsSemisimpleRepresentation ρ]
    (E : ∀ v, ρ.Equiv (krep (S v)))
    (hρ : ∀ k x y, ⟪ρ k x, ρ k y⟫_ℂ = ⟪x, y⟫_ℂ)
    (constant moving : g → Module.End ℂ V)
    (hAffine : ∀ v Z, (E v).symm.toLinearEquiv.lieConj ((S v).action Z) =
      constant Z + (v.val : ℂ) • moving Z)
    (N : Subrepresentation ρ)
    (hLowest : ∀ x : isotypic (rrep δ) ρ, x.val ∈ N.toSubmodule)
    (hStable : ∀ v X x, x ∈ N.toSubmodule →
      (E v).symm ((S v).action X (E v x)) ∈ N.toSubmodule)
    (pδ : (Fin δ.dim → ℂ) →ₗ⋆[ℂ] (Fin δ.dim → ℂ) →ₗ[ℂ] ℂ)
    (hsδ : pδ.IsSymm) (hpδ : ∀ x ≠ 0, 0 < (pδ x x).re)
    (hiδ : ∀ k x y, pδ ((rrep δ) k x) ((rrep δ) k y) = pδ x y)
    (pτ : (Fin τ.dim → ℂ) →ₗ⋆[ℂ] (Fin τ.dim → ℂ) →ₗ[ℂ] ℂ)
    (hsτ : pτ.IsSymm) (hpτ : ∀ x ≠ 0, 0 < (pτ x x).re)
    (hiτ : ∀ k x y, pτ ((rrep τ) k x) ((rrep τ) k y) = pτ x y)
    (Z : gᵣ) (u : isotypic (rrep δ) ρ) (w : isotypic (rrep τ) ρ)
    (hSym : ∀ x y, ⟪moving (1 ⊗ₜ[ℝ] Z) x, y⟫_ℂ = ⟪x, moving (1 ⊗ₜ[ℝ] Z) y⟫_ℂ)
    (hdet : ⟪w.val, moving (1 ⊗ₜ[ℝ] Z) u.val⟫_ℂ ≠ 0) :
    let Q := fun v ↦ Representations.intertwinerImage (D.long v)
    ∀ H : ∀ v, (Q v).V →ₗ⋆[ℂ] (Q v).V →ₗ[ℂ] ℂ,
    (∀ v, IsInvariantHermitianForm (krep (Q v)) (realLieAction (Q v).action) (H v)) →
    (∀ v, (H v).Nondegenerate) →
    (∀ v (x y : isotypic (rrep δ) ρ),
      H v (Representations.linearMap (D.quotient v) (E v x))
        (Representations.linearMap (D.quotient v) (E v y)) = ⟪x.val, y.val⟫_ℂ) →
    MovingSignResidualSigns Y δ τ := by
  intro Q H hH hnd hNorm
  have hε : SeparatingPointFamily (fun k : Kᵣ ↦ (ε k).ofConv) :=
    fun a b h ↦ compactOriginalRealPoints_separating n a b (fun k ↦ h (WithConv.toConv k))
  letI : IsIrreducible (rrep δ) := restriction_irreducible ε hε δ.action δ.simple
  letI : IsIrreducible (rrep τ) := restriction_irreducible ε hε τ.action τ.simple
  letI (v : SignDeformationRay) : IsSemisimpleRepresentation (krep (Q v)) :=
    restriction_semisimple ε hε (originalCompact_isLinearlyReductive n) (Q v).coaction
  let π (v : SignDeformationRay) := (E v).symm.toLinearEquiv.lieConj.toLieHom.comp (S v).action
  let q (v : SignDeformationRay) := (Representations.restrictMorphism ε (D.quotient v)).comp (E v).toIntertwiningMap
  let j : N.toRepresentation.IntertwiningMap ρ := ⟨N.toSubmodule.subtype, fun _ ↦ rfl⟩
  have hN (v : SignDeformationRay) (B : UniversalEnvelopingAlgebra ℂ g) (x : V)
      (hx : x ∈ N.toSubmodule) : lift ℂ (π v) B x ∈ N.toSubmodule := by
    induction B using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing x with
    | «ι» X =>
      rw [lift_ι_apply]
      change (E v).symm ((S v).action X (E v x)) ∈ N.toSubmodule
      exact hStable v X x hx
    | algebraMap c =>
      simpa only [Algebra.algebraMap_eq_smul_one, map_smul, map_one, LinearMap.smul_apply,
        Module.End.one_apply] using N.toSubmodule.smul_mem c hx
    | add B C hB hC =>
      simpa only [map_add, LinearMap.add_apply] using N.toSubmodule.add_mem (hB x hx) (hC x hx)
    | mul B C hB hC =>
      simpa only [map_mul, Module.End.mul_apply] using hB _ (hC x hx)
  have hqLie (v : SignDeformationRay) (X : g) (x : V) :
      q v (π v X x) = (Q v).action X (q v x) := by
    change Representations.linearMap (D.quotient v) (E v ((E v).symm ((S v).action X (E v x)))) = _
    rw [(E v).apply_symm_apply]
    exact (Representations.morphism_intertwines (D.quotient v)).1 X (E v x)
  have hqEnv (v : SignDeformationRay) (B : UniversalEnvelopingAlgebra ℂ g) (x : V) :
      q v (lift ℂ (π v) B x) = lift ℂ (Q v).action B (q v x) := by
    induction B using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing x with
    | «ι» X => simpa only [lift_ι_apply] using hqLie v X x
    | algebraMap c => simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one,
        LinearMap.smul_apply, Module.End.one_apply]
    | add B C hB hC => simp only [map_add, LinearMap.add_apply, hB, hC]
    | mul B C hB hC => simp only [map_mul, Module.End.mul_apply, hB, hC]
  obtain ⟨d, hd⟩ := D.detectingDimension
  have hdᵣ (v : SignDeformationRay) : FiniteDimensional ℂ (isotypic (rrep τ) (krep (Q v))) ∧
      Module.finrank ℂ (isotypic (rrep τ) (krep (Q v))) = d := by
    have hτ : τ.isotypic (Q v).coaction = isotypic (rrep τ) (krep (Q v)) :=
      compactType_isotypic_eq_point_isotypic ε hε τ (Q v).coaction
    exact hτ ▸ hd v
  letI (v : SignDeformationRay) := (hdᵣ v).1
  have hu : u ≠ 0 := by
    intro hu
    apply hdet
    simp [hu]
  obtain ⟨b, hb⟩ := exists_negative_on_selected_compact_family (rrep τ) (rrep δ) ρ
    pτ hsτ hpτ hiτ pδ hsδ hpδ hiδ hρ (fun v ↦ lift ℂ (π v)) constant moving
    (fun v X ↦ by rw [lift_ι_apply]; exact hAffine v X)
    (fun v ↦ krep (Q v)) (fun v ↦ (Q v).action)
    (fun v ↦ SectionThree.isSimpleModule_of_irreducible_pair (Q v) ε hε (D.imageIrreducible v))
    (fun k X ↦ atPoint (ε k).ofConv (Pₙ n).adjoint X)
    (fun v k X x ↦ (Q v).atPoint_action (ε k).ofConv X x)
    (fun _ ↦ N) (fun v ↦ (q v).comp j) (fun _ x ↦ hLowest x) hN
    (fun v B x ↦ hqEnv v B x.val) ⟨u, hu⟩ d (fun v ↦ (hdᵣ v).2)
    H (fun v ↦ (hH v).1) (fun v ↦ (hnd v).1) (fun v ↦ (hH v).2.1)
    (fun v ↦ sesquilinear_envelopingAdjoint_of_real_invariance (Q v).action (Q v).action
      (H v) (hH v).2.2) hNorm Z u w hSym hdet
  have hqU (x : V) (hx : x ∈ isotypic (rrep δ) ρ) : q v₀ x ∈ isotypic (rrep δ) (krep (Q v₀)) := by
    obtain ⟨a, rfl⟩ := hx
    induction a using TensorProduct.induction_on with
    | zero => simp only [map_zero, Submodule.zero_mem]
    | add a b ha hb => simpa only [map_add] using Submodule.add_mem _ ha hb
    | tmul f y => exact ⟨(q v₀).comp f ⊗ₜ[ℂ] y, rfl⟩
  refine D.residualSigns_of_initialImage (movingSignResidualSigns_of_realPointForm (Q v₀) δ τ
    (H v₀) (hH v₀) (hnd v₀) ⟨⟨q v₀ u, hqU u u.property⟩, ?_⟩ ⟨b, hb⟩)
  change 0 < (H v₀ (Representations.linearMap (D.quotient v₀) (E v₀ u))
    (Representations.linearMap (D.quotient v₀) (E v₀ u))).re
  rw [hNorm v₀ u u]
  simpa only [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex] using
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (fun hz ↦ hu (Subtype.ext hz)))

end Deformation

/-- The dual quotient is obtained from the same normalized ordinary
module, by transporting the specified initial quotient morphism. -/
def MovingSignDualInitial {S Y : Representations.{0} (Pₙ n)} (q : S ⟶ Y) : Prop :=
  ∃ (I : (centralDualFunctor n).obj S ≅ S) (q' : S ⟶ (centralDualFunctor n).obj Y),
    Function.Surjective (Representations.linearMap q') ∧ I.hom ≫ q' = (centralDualFunctor n).map q

namespace MovingSignInstances

scoped instance movingSignAdjointComodule (n : ℕ) :
    TauCeti.Comodule ℂ (Aₙ n) (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  (Pₙ n).adjoint

end MovingSignInstances

open scoped MovingSignInstances

section AffineDetection

local notation "ε" => complexPointHom (A₀ₙ n)
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "ρ" X => signPointRestriction ε (Representations.coaction X)
local notation "μ" δ => signPointRestriction ε (CompactType.action δ)
local notation "α" => signPointRestriction ε (Pₙ n).adjoint
local notation "𝔭" => (originalNativeCompactWeightData n).noncompact

/-- The central direction for sorting and the affine compact model used
in (D3) and (D4). The detecting tensor lies in the noncompact tangent space
tensored with the lowest compact type and belongs to the detecting
isotypic space. -/
structure MovingSignAffineDetectionData {S S' : SignDeformationRay → Representations.{0} (Pₙ n)}
    (inclusion : ∀ v, S' v ⟶ S v) (δ τ : CompactType (A₀ₙ n)) where
  reference : Representations.{0} (Pₙ n)
  transport : ∀ v, reference.V ≃ₗ[ℂ] (S v).V
  compactTransport : ∀ v,
    (transport v).toLinearMap.rTensor (Aₙ n) ∘ₗ reference.coact = (S v).coact ∘ₗ (transport v).toLinearMap
  selectedTransport : ∀ v, (S' v₀).V ≃ₗ[ℂ] (S' v).V
  selectedCompactTransport : ∀ v, (selectedTransport v).toLinearMap.rTensor (Aₙ n) ∘ₗ (S' v₀).coact =
    (S' v).coact ∘ₗ (selectedTransport v).toLinearMap
  transport_inclusion : ∀ v x,
    transport v ((transport v₀).symm (Representations.linearMap (inclusion v₀) x)) =
      Representations.linearMap (inclusion v) (selectedTransport v x)
  initialAction : g →ₗ[ℂ] Module.End ℂ reference.V
  direction : g →ₗ[ℂ] Module.End ℂ reference.V
  affine : ∀ v X,
    (transport v).symm.lieConj ((S v).action X) = initialAction X + (v.val : ℂ) • direction X
  fibre : Type
  [fibreGroup : AddCommGroup fibre]
  [fibreModule : Module ℂ fibre]
  evaluation : reference.V →ₗ[ℂ] fibre
  rayEvaluation : ∀ v, (S v).V →ₗ[ℂ] fibre
  evaluationTransport : ∀ v x, rayEvaluation v (transport v x) = evaluation x
  splitFunctional : Module.Dual ℂ g
  sortingLevi : LieSubalgebra ℂ g
  splitFunctional_zero_on_derived : ∀ X : sortingLevi,
    X ∈ LieAlgebra.derivedSeries ℂ sortingLevi 1 → splitFunctional X.val = 0
  evaluatedDirection : ∀ X x, evaluation (direction X x) = splitFunctional X • evaluation x
  lowest : (μ δ).IntertwiningMap (ρ reference)
  directionOnLowest : ((α).tprod (μ δ)).IntertwiningMap (ρ reference)
  directionOnLowest_apply : ∀ X x, directionOnLowest (X ⊗ₜ[ℂ] x) = direction X (lowest x)
  detects : ∃ x : isotypic (μ τ) ((α).tprod (μ δ)),
    x.val ∈ LinearMap.range ((𝔭).subtype.toLinearMap.rTensor (Fin δ.dim → ℂ)) ∧
    directionOnLowest x ∈ LinearMap.range
      ((transport v₀).symm.toLinearMap.comp (Representations.linearMap (inclusion v₀))) ∧
    evaluation (directionOnLowest x) ≠ 0

theorem movingSign_noncompactTensor_mem_range
    (δ : CompactType (A₀ₙ n)) {W : Type} [AddCommGroup W] [Module ℂ W]
    (f : W →ₗ[ℂ] 𝔭) (x : W ⊗[ℂ] (Fin δ.dim → ℂ)) :
    (((𝔭).subtype.toLinearMap.comp f).rTensor (Fin δ.dim → ℂ)) x ∈
      LinearMap.range ((𝔭).subtype.toLinearMap.rTensor (Fin δ.dim → ℂ)) := by
  refine ⟨(f.rTensor (Fin δ.dim → ℂ)) x, ?_⟩
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]

end AffineDetection

/-- The conclusions of the algebraic deformation on the specified ordinary
ray. The map at zero is part of the assertion. The quotient forms are
normalized on the lowest isotypic space by the opposite-induction pairing
in the construction of this result. -/
def MovingSignRayConclusion
    (S T : SignDeformationRay → Representations.{0} (Pₙ n)) (Y : Representations.{0} (Pₙ n))
    (q₀ : S v₀ ⟶ Y) (δ τ : CompactType (A₀ₙ n)) : Prop :=
  ∃ D : MovingSignRayIntertwiners S T Y q₀ δ τ,
    ((∀ v, letI := δ.action; letI := (S v).coaction
      Module.finrank ℂ (TauCeti.Comodule.Hom ℂ (Aₙ n) (Fin δ.dim → ℂ) (S v).V) = 1) ∧
     (∀ v, letI := δ.action; letI := (D.selectedSource v).coaction
      Module.finrank ℂ (TauCeti.Comodule.Hom ℂ (Aₙ n) (Fin δ.dim → ℂ) (D.selectedSource v).V) = 1)) ∧
    (∃ d : ℕ, ∀ v,
      FiniteDimensional ℂ (τ.isotypic (Representations.intertwinerImage (D.long v)).coaction) ∧
      Module.finrank ℂ (τ.isotypic (Representations.intertwinerImage (D.long v)).coaction) = d) ∧
    (∀ v, let Q := Representations.intertwinerImage (D.long v)
      ∃ (H : Q.InvariantHermitianForm (originalSymplecticPairConjugation n))
        (B : (T v).V →ₗ⋆[ℂ] (S v).V →ₗ[ℂ] ℂ),
        H.toForm.Nondegenerate ∧ B.SeparatingLeft ∧
        (∀ x ∈ δ.isotypic Q.coaction, x ≠ 0 → 0 < (H.toForm x x).re) ∧
        (let hB := compactCoordinateAlgebraicPointsSeparate n
         let hP := (originalSymplecticCartanPair n).preservesBracket
         ∃ e : Q ≅ Representations.restrictedHermitianDual Q (originalSymplecticPairConjugation n) hB hP,
           e.hom = H.toDualMorphism hB hP) ∧
        ∃ c : ℂ, c ≠ 0 ∧
          (∀ x y : (S v).V,
            H.toForm (Representations.linearMap (D.quotient v) x) (Representations.linearMap (D.quotient v) y) =
              B (Representations.linearMap (c • D.fullLong v) x) y) ∧
          (∀ x y : (D.selectedSource v).V,
            let q := Representations.linearMap (Representations.intertwinerToImage (D.long v))
            H.toForm (q x) (q y) =
              B (Representations.linearMap (D.targetInclusion v) (c • Representations.linearMap (D.long v) x))
                (Representations.linearMap (D.inclusion v) y))) ∧
    MovingSignDualInitial q₀ ∧ Nonempty (MovingSignAffineDetectionData D.inclusion δ τ) ∧
    MovingSignResidualSigns Y δ τ

/-- The ordinary inducing module and the quotient morphism chosen
before the deformation parameter is introduced. -/
structure MovingSignInitialQuotient {n : ℕ}
    (Y : Representations.{0} (originalSymplecticCartanPair n).pairCoordinates) where
  source : Representations.{0} (originalSymplecticCartanPair n).pairCoordinates
  quotient : source ⟶ Y

def MovingSignInitialQuotient.ofPrescribed {n : ℕ}
    {Y Z : Representations.{0} (originalSymplecticCartanPair n).pairCoordinates}
    (hq : OrdinaryInduction.ComparisonData.IsPrescribedQuotient Y Z) :
    MovingSignInitialQuotient Y :=
  ⟨Z, Classical.choose hq.2⟩

/-- The quotient on the ray at zero agrees with the initially chosen
ordinary quotient under the identification of their sources. -/
def MovingSignRayFrom {n : ℕ}
    {Y : Representations.{0} (originalSymplecticCartanPair n).pairCoordinates}
    (start : MovingSignInitialQuotient Y)
    (δ τ : CompactType (compactSymplecticCoordinateAlgebra n)) : Prop :=
  ∃ (S T : SignDeformationRay → Representations.{0} (originalSymplecticCartanPair n).pairCoordinates)
    (q₀ : S v₀ ⟶ Y),
    (∃ e : start.source ≅ S v₀, e.hom ≫ q₀ = start.quotient) ∧
    Function.Surjective (Representations.linearMap q₀) ∧ MovingSignRayConclusion S T Y q₀ δ τ

/-- In the ordinary source originally supplied with the quotient, the
kernel is the inverse image of the kernel of the normalized long
operator on the ray at zero. -/
theorem MovingSignRayFrom.initialKernel {n : ℕ}
    {Y : Representations.{0} (originalSymplecticCartanPair n).pairCoordinates}
    {start : MovingSignInitialQuotient Y} {δ τ : CompactType (compactSymplecticCoordinateAlgebra n)}
    (h : MovingSignRayFrom start δ τ) :
    ∃ (S T : SignDeformationRay → Representations.{0} (originalSymplecticCartanPair n).pairCoordinates)
      (q₀ : S v₀ ⟶ Y) (D : MovingSignRayIntertwiners S T Y q₀ δ τ)
      (e : start.source ≅ S v₀), e.hom ≫ q₀ = start.quotient ∧
      (Representations.linearMap start.quotient).ker =
        (Representations.linearMap (D.fullLong v₀)).ker.comap (Representations.linearMap e.hom) := by
  obtain ⟨S, T, q₀, ⟨e, he⟩, _, D, _⟩ := h
  refine ⟨S, T, q₀, D, e, he, ?_⟩
  rw [← he, Representations.linearMap_comp, D.fullLong_ker_at_zero]
  ext x
  simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mem_comap]

theorem MovingSignRayFrom.residualSigns {n : ℕ}
    {Y : Representations.{0} (originalSymplecticCartanPair n).pairCoordinates}
    {start : MovingSignInitialQuotient Y} {δ τ : CompactType (compactSymplecticCoordinateAlgebra n)}
    (h : MovingSignRayFrom start δ τ) : MovingSignResidualSigns Y δ τ := by
  obtain ⟨S, T, q₀, _, _, hRay⟩ := h
  obtain ⟨_, _, _, _, _, _, hsigns⟩ := hRay
  exact hsigns

namespace MovingSignInstances

scoped instance movingSignCompactPointsTopology (n : ℕ) :
    TopologicalSpace (points ℝ (Spec (CommRingCat.of (A₀ₙ n))) ℝ) :=
  realPointsTopology (Spec (CommRingCat.of (A₀ₙ n)))

scoped instance movingSignCompactPointsT2 (n : ℕ) :
    T2Space (points ℝ (Spec (CommRingCat.of (A₀ₙ n))) ℝ) :=
  realPoints_t2Space (Spec (CommRingCat.of (A₀ₙ n)))

open scoped CategoryTheory.MonObj in
scoped instance movingSignCompactPointsTopologicalGroup (n : ℕ) :
    IsTopologicalGroup (points ℝ (Spec (CommRingCat.of (A₀ₙ n))) ℝ) :=
  realPoints_isTopologicalGroup (G := Spec (CommRingCat.of (A₀ₙ n)))

end MovingSignInstances

open scoped MovingSignInstances

section HaarDeformation

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "Kᵣ" => WithConv ((A₀ₙ n) →ₐ[ℝ] ℝ)
local notation "K" => points ℝ (Spec (CommRingCat.of (A₀ₙ n))) ℝ
local notation "κ" => CompactRealPoints.pointHom (A₀ₙ n)
local notation "ε" => complexPointHom (A₀ₙ n)
local notation "gᵣ" => LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "g" => ℂ ⊗[ℝ] gᵣ
local notation "ρK" X => signPointRestriction κ (Representations.coaction X)
local notation "ρᵣ" X => signPointRestriction ε (Representations.coaction X)
local notation "μ" δ => signPointRestriction ε (CompactType.action δ)
local notation "α" => signPointRestriction ε (Pₙ n).adjoint

open scoped CategoryTheory.MonObj in
set_option maxHeartbeats 3900000 in
/-- Apply Theorem 3.12 to the normalized forms obtained from the mixed
compact Haar pairings. The compact transport and detecting tensor are
those of the specified algebraic ordinary family. -/
theorem MovingSignRayIntertwiners.conclusion_of_compactHaar
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {S T : SignDeformationRay → Representations.{0} (Pₙ n)} {Y : Representations.{0} (Pₙ n)}
    {q₀ : S v₀ ⟶ Y} {δ τ : CompactType (A₀ₙ n)} (D : MovingSignRayIntertwiners S T Y q₀ δ τ)
    (hDual : MovingSignDualInitial q₀) (X₀ : Representations.{0} (Pₙ n))
    (E : ∀ v, X₀.V ≃ₗ[ℂ] (S v).V)
    (hE : ∀ v, (E v).toLinearMap.rTensor (Aₙ n) ∘ₗ X₀.coact = (S v).coact ∘ₗ (E v).toLinearMap)
    (E' : ∀ v, (D.selectedSource v₀).V ≃ₗ[ℂ] (D.selectedSource v).V)
    (hE' : ∀ v, (E' v).toLinearMap.rTensor (Aₙ n) ∘ₗ (D.selectedSource v₀).coact =
      (D.selectedSource v).coact ∘ₗ (E' v).toLinearMap)
    (hSelected : ∀ v x, E v ((E v₀).symm (Representations.linearMap (D.inclusion v₀) x)) =
      Representations.linearMap (D.inclusion v) (E' v x))
    (π₀ Δ : g →ₗ[ℂ] Module.End ℂ X₀.V)
    (hAff : ∀ v X, (E v).symm.lieConj ((S v).action X) = π₀ X + (v.val : ℂ) • Δ X)
    (hCov : ∀ (k : K) X x, (ρK X₀) k (Δ X x) = Δ (atPoint (κ k).ofConv (Pₙ n).adjoint X) ((ρK X₀) k x))
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (ev₀ : X₀.V →ₗ[ℂ] V) (ev : ∀ v, (S v).V →ₗ[ℂ] V)
    (evOpp : ∀ v, (T v).V →ₗ[ℂ] V) (he : ∀ v x, ev v (E v x) = ev₀ x)
    (ζ : Module.Dual ℂ g) (hζ : ∀ X, ζ (realLieConjugation _ X) = (starRingEnd ℂ) (ζ X))
    (L : LieSubalgebra ℂ g)
    (hCentral : ∀ X : L, X ∈ LieAlgebra.derivedSeries ℂ L 1 → ζ X.val = 0)
    (hEval : ∀ X x, ev₀ (Δ X x) = ζ X • ev₀ x)
    (mK : Measure K) (p : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hPair : ∀ v : SignDeformationRay,
      ∃ (B : (T v).V →ₗ⋆[ℂ] (S v).V →ₗ[ℂ] ℂ) (H : (S v).V →ₗ⋆[ℂ] (S v).V →ₗ[ℂ] ℂ)
        (e : Representation.Equiv (ρK (S v)) (ρK (T v))),
        (∀ y x, B y x = ∫ k, p (evOpp v ((ρK (T v)) k y)) (ev v ((ρK (S v)) k x)) ∂mK) ∧
        B.SeparatingLeft ∧ (∀ k y x, B ((ρK (T v)) k y) ((ρK (S v)) k x) = B y x) ∧
        (∀ (X : gᵣ) y x, B ((T v).action (1 ⊗ₜ[ℝ] X) y) x +
          B y ((S v).action (1 ⊗ₜ[ℝ] X) x) = 0) ∧
        H.IsSymm ∧ (∀ x ≠ 0, 0 < (H x x).re) ∧
        (∀ k x y, H ((ρK (S v)) k x) ((ρK (S v)) k y) = H x y) ∧
        (∀ x, evOpp v (e x) = ev v x) ∧ ∀ x y, B (e x) y = H x y)
    (hm : ∀ v, letI := δ.action; letI := (S v).coaction
      Module.finrank ℂ (TauCeti.Comodule.Hom ℂ (Aₙ n) (Fin δ.dim → ℂ) (S v).V) = 1)
    (a : (μ δ).IntertwiningMap (ρᵣ X₀)) (U : ((α).tprod (μ δ)).IntertwiningMap (ρᵣ X₀))
    (hU : ∀ X x, U (X ⊗ₜ[ℂ] x) = Δ X (a x))
    (hDet : ∃ x : isotypic (μ τ) ((α).tprod (μ δ)),
      x.val ∈ LinearMap.range ((originalNativeCompactWeightData n).noncompact.subtype.toLinearMap.rTensor
        (Fin δ.dim → ℂ)) ∧ ev₀ (U x) ≠ 0) :
    MovingSignRayConclusion S T Y q₀ δ τ := by
  let φ := (Spec.mapMulEquiv (R := ℝ) (S := (A₀ₙ n)) (T := ℝ)).symm
  have hκφ (k : Kᵣ) : κ (φ.symm k) = ε k := by
    change ε (φ (φ.symm k)) = ε k
    rw [φ.apply_symm_apply]
  have hκAction {W : Type} [AddCommGroup W] [Module ℂ W]
      (c : TauCeti.Comodule ℂ (Aₙ n) W) (k : Kᵣ) (z : W) :
      signPointRestriction κ c (φ.symm k) z = signPointRestriction ε c k z := by
    change atPoint (κ (φ.symm k)).ofConv c z = atPoint (ε k).ofConv c z
    rw [hκφ k]
  have hε : SeparatingPointFamily (fun k ↦ (ε k).ofConv) :=
    fun a b hab ↦ compactOriginalRealPoints_separating n a b (fun k ↦ hab (WithConv.toConv k))
  have hκ : SeparatingPointFamily (fun k ↦ (κ k).ofConv) := by
    intro a b hab
    apply hε a b
    intro k
    change (ε k).ofConv a = (ε k).ofConv b
    rw [← hκφ k]
    exact hab (φ.symm k)
  obtain ⟨pδ, hsδ, hiδ, hpδ⟩ := exists_positive_invariant_form_of_compactPoints κ
    (CompactRealPoints.continuous_evaluation (A₀ₙ n)) δ.action
  obtain ⟨pτ, hsτ, hiτ, hpτ⟩ := exists_positive_invariant_form_of_compactPoints κ
    (CompactRealPoints.continuous_evaluation (A₀ₙ n)) τ.action
  have hiδᵣ (k) (x y) : pδ ((μ δ) k x) ((μ δ) k y) = pδ x y := by
    rw [← hκAction δ.action k x, ← hκAction δ.action k y]
    exact hiδ (φ.symm k) x y
  have hiτᵣ (k) (x y) : pτ ((μ τ) k x) ((μ τ) k y) = pτ x y := by
    rw [← hκAction τ.action k x, ← hκAction τ.action k y]
    exact hiτ (φ.symm k) x y
  have hchoose := hPair
  choose B H e hB hSep hBK hBL hHs hHp hHK hEv hBH using hchoose
  let h₀ := ((H v₀).comp (E v₀).toLinearMap).compl₂ (E v₀).toLinearMap
  have hhs : h₀.IsSymm := ⟨fun x y ↦ (hHs v₀).eq (E v₀ x) (E v₀ y)⟩
  have hhp (x : X₀.V) (hx : x ≠ 0) : 0 < (h₀ x x).re := by
    apply hHp v₀ (E v₀ x)
    intro hEx
    exact hx ((E v₀).injective (hEx.trans (map_zero (E v₀)).symm))
  have hInt (v : SignDeformationRay) (x y : (S v).V) :
      H v x y = ∫ k, p (ev v ((ρK (S v)) k x)) (ev v ((ρK (S v)) k y)) ∂mK := by
    rw [← hBH, hB]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun k ↦ ?_
    have hk : (ρK (T v)) k (e v x) = e v ((ρK (S v)) k x) :=
      (Representation.IntertwiningMap.isIntertwining (ρK (S v)) (ρK (T v))
        (e v).toIntertwiningMap k x).symm
    change p (evOpp v ((ρK (T v)) k (e v x))) (ev v ((ρK (S v)) k y)) =
      p (ev v ((ρK (S v)) k x)) (ev v ((ρK (S v)) k y))
    rw [hk, hEv v]
  have hInt₀ (v : SignDeformationRay) (x y : X₀.V) :
      H v (E v x) (E v y) = ∫ k, p (ev₀ ((ρK X₀) k x)) (ev₀ ((ρK X₀) k y)) ∂mK := by
    rw [hInt]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun k ↦ ?_
    have h (w : X₀.V) : ev v ((ρK (S v)) k (E v w)) = ev₀ ((ρK X₀) k w) := by
      have hnat : (ρK (S v)) k (E v w) = E v ((ρK X₀) k w) :=
        atPoint_natural (κ k).ofConv (c := X₀.coaction) (d := (S v).coaction)
          (E v).toLinearMap (hE v) w
      exact (congrArg (ev v) hnat).trans (he v ((ρK X₀) k w))
    change p (ev v ((ρK (S v)) k (E v x))) (ev v ((ρK (S v)) k (E v y))) =
      p (ev₀ ((ρK X₀) k x)) (ev₀ ((ρK X₀) k y))
    rw [h x, h y]
  have hForm (v : SignDeformationRay) (x y : X₀.V) : H v (E v x) (E v y) = h₀ x y :=
    (hInt₀ v x y).trans (hInt₀ v₀ x y).symm
  let Eᵣ (v : SignDeformationRay) : Representation.Equiv (ρᵣ X₀) (ρᵣ (S v)) :=
    Representation.Equiv.mk (E v) (fun k ↦ LinearMap.ext fun x ↦
      (atPoint_natural (ε k).ofConv (c := X₀.coaction) (d := (S v).coaction)
        (E v).toLinearMap (hE v) x).symm)
  have hK₀ (k : Kᵣ) (x y : X₀.V) : h₀ ((ρᵣ X₀) k x) ((ρᵣ X₀) k y) = h₀ x y := by
    have hk (z : X₀.V) :
        (ρK (S v₀)) (φ.symm k) (E v₀ z) = E v₀ ((ρᵣ X₀) k z) :=
      (hκAction (S v₀).coaction k (E v₀ z)).trans
        (atPoint_natural (ε k).ofConv (c := X₀.coaction) (d := (S v₀).coaction)
          (E v₀).toLinearMap (hE v₀) z)
    change H v₀ (E v₀ ((ρᵣ X₀) k x)) (E v₀ ((ρᵣ X₀) k y)) =
      H v₀ (E v₀ x) (E v₀ y)
    rw [← hk x, ← hk y]
    exact hHK v₀ (φ.symm k) (E v₀ x) (E v₀ y)
  letI : IsIrreducible (μ δ) := restriction_irreducible ε hε δ.action δ.simple
  letI : IsIrreducible (μ τ) := restriction_irreducible ε hε τ.action τ.simple
  letI : IsSemisimpleRepresentation (ρᵣ X₀) :=
    restriction_semisimple ε hε (originalCompact_isLinearlyReductive n) X₀.coaction
  letI (v : SignDeformationRay) : IsSemisimpleRepresentation (ρK (S v)) :=
    restriction_semisimple κ hκ (originalCompact_isLinearlyReductive n) (S v).coaction
  letI : IsIrreducible ((pointRepresentation δ.action).comp κ) :=
    restriction_irreducible κ hκ δ.action δ.simple
  have hmult (v : SignDeformationRay) : Module.finrank ℂ
      ((signPointRestriction κ δ.action).IntertwiningMap (ρK (S v))) = 1 :=
    (restrictionHomEquiv κ hκ δ.action (S v).coaction).finrank_eq.symm.trans (hm v)
  have hQ (v : SignDeformationRay) := D.normalizedQuotientForm v κ hκ pδ hsδ hpδ hiδ
    (B v) (hSep v) (H v) (hHs v) (hHp v) (e v) (hBH v) (hBK v) (hBL v) (hmult v)
  choose F hFi hFnd hFpos hFn hPullback using hQ
  obtain ⟨Y₀, u, w, hW⟩ := exists_real_detecting_coefficient_of_evaluated_tensor
    (μ τ) α (μ δ) (ρᵣ X₀) a Δ U hU ev₀ (hDet.imp (fun _ h ↦ h.2)) pτ hsτ hpτ hiτᵣ h₀ hhs hhp hK₀
  let z₀ := (1 : ℂ) ⊗ₜ[ℝ] Y₀
  let b (k : K) := atPoint (κ k).ofConv (Pₙ n).adjoint z₀
  have hReal (k : K) : (starRingEnd ℂ) (ζ (b k)) = ζ (b k) := by
    have hz : realLieConjugation _ z₀ = z₀ := by simp [z₀, realLieConjugation]
    have hk := compactOriginalAdjoint_conjugation n (κ k) z₀
    rw [show (CoordinateConjugation.complexification (A₀ₙ n)).point (κ k) = κ k from
      complexificationConjugation_fixed_realPoint (φ k).ofConv, hz] at hk
    rw [← hζ, show realLieConjugation _ (b k) = b k from hk]
  have hSym := moving_action_symmetric_of_compactIntegral (ρK X₀) ev₀ (Δ z₀) (fun k ↦ ζ (b k))
    hReal (fun k x ↦ by rw [hCov, hEval]) mK p h₀ (hInt₀ v₀)
  let : InnerProductSpace.Core ℂ X₀.V := positiveHermitianCore h₀ hhs hhp
  let : NormedAddCommGroup X₀.V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ X₀.V := InnerProductSpace.ofCore inferInstance
  have hFReal (v : SignDeformationRay) :
      let Q := Representations.intertwinerImage (D.long v)
      IsInvariantHermitianForm (ρᵣ Q) (realLieAction Q.action) (F v) := by
    let Q := Representations.intertwinerImage (D.long v)
    refine ⟨(hFi v).1, fun k x y ↦ ?_, (hFi v).2.2⟩
    change F v ((ρᵣ Q) k x) ((ρᵣ Q) k y) = F v x y
    rw [← hκAction Q.coaction k x, ← hκAction Q.coaction k y]
    exact (hFi v).2.1 (φ.symm k) x y
  let i₀ := Representations.linearMap (D.inclusion v₀)
  let i := (E v₀).symm.toLinearMap.comp i₀
  let j := Representations.restrictMorphism ε (D.inclusion v₀)
  let N := ((Eᵣ v₀).symm.toIntertwiningMap.comp j).range
  let W := N.toSubmodule
  have hStable (v : SignDeformationRay) (X : g) (y : X₀.V) (hy : y ∈ W) :
      (E v).symm ((S v).action X (E v y)) ∈ W := by
    obtain ⟨u, rfl⟩ := hy
    let z := (D.selectedSource v).action X (E' v u)
    refine ⟨(E' v).symm z, (E v).injective ?_⟩
    change E v (i ((E' v).symm z)) = E v ((E v).symm ((S v).action X (E v (i u))))
    simp only [i, i₀, LinearMap.comp_apply, LinearEquiv.coe_coe,
      hSelected, LinearEquiv.apply_symm_apply]
    exact (Representations.morphism_intertwines (D.inclusion v)).1 X (E' v u)
  have hΔ (X : g) (y : X₀.V) (hy : y ∈ W) : Δ X y ∈ W := by
    let v₁ : SignDeformationRay := ⟨1, by
      change (0 : ℝ) ≤ 1
      exact zero_le_one⟩
    have hr (v : SignDeformationRay) :
        (E v).symm ((S v).action X (E v y)) = π₀ X y + (v.val : ℂ) • Δ X y :=
      DFunLike.congr_fun (hAff v X) y
    have h₀ : π₀ X y ∈ W := by
      simpa only [hr, Subtype.coe_mk, Complex.ofReal_zero, zero_smul, add_zero] using hStable v₀ X y hy
    have h₁ : π₀ X y + Δ X y ∈ W := by
      simpa only [hr, v₁, Subtype.coe_mk, Complex.ofReal_one, one_smul] using hStable v₁ X y hy
    simpa only [add_sub_cancel_left] using W.sub_mem h₁ h₀
  have hj : Function.Injective j := by
    have hleft : Function.LeftInverse (Representations.linearMap (D.projection v₀)) j := by
      intro u
      exact LinearMap.congr_fun (congrArg Representations.linearMap (D.split v₀)) u
    exact hleft.injective
  have hdim : Module.finrank ℂ ((μ δ).IntertwiningMap (ρᵣ (D.selectedSource v₀))) = 1 :=
    (restrictionHomEquiv ε hε δ.action (D.selectedSource v₀).coaction).finrank_eq.symm.trans
      (D.selectedLowestMultiplicity v₀ (hm v₀))
  letI := Module.nontrivial_of_finrank_eq_succ hdim
  obtain ⟨f, hf⟩ := exists_ne (0 : (μ δ).IntertwiningMap (ρᵣ (D.selectedSource v₀)))
  have hjf : j.comp f ≠ 0 := by
    intro hz
    apply hf
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro u
    apply hj
    have hzu : j (f u) = 0 :=
      congrArg (fun b : (μ δ).IntertwiningMap (ρᵣ (S v₀)) ↦ b u) hz
    change j (f.toLinearMap u) = 0 at hzu
    rw [Representation.IntertwiningMap.zero_toLinearMap, LinearMap.zero_apply, map_zero]
    exact hzu
  have hdim₀ : Module.finrank ℂ ((μ δ).IntertwiningMap (ρᵣ (S v₀))) = 1 :=
    (restrictionHomEquiv ε hε δ.action (S v₀).coaction).finrank_eq.symm.trans (hm v₀)
  have hLowestMap (k : (μ δ).IntertwiningMap (ρᵣ X₀)) (u : Fin δ.dim → ℂ) : k u ∈ W := by
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (j.comp f) hjf).mp hdim₀
      ((Eᵣ v₀).toIntertwiningMap.comp k)
    refine ⟨c • f u, (E v₀).injective ?_⟩
    change E v₀ ((E v₀).symm (i₀ (c • f u))) = E v₀ (k u)
    rw [LinearEquiv.apply_symm_apply, map_smul]
    exact DFunLike.congr_fun hc u
  have hLowest (x : isotypic (μ δ) (ρᵣ X₀)) : x.val ∈ W := by
    obtain ⟨t, ht⟩ := x.property
    rw [← ht]
    clear ht x
    induction t using TensorProduct.induction_on with
    | zero => simpa only [map_zero] using W.zero_mem
    | tmul f u => exact hLowestMap f u
    | add x y hx hy => simpa only [map_add] using W.add_mem hx hy
  have hU_mem (t : g ⊗[ℂ] (Fin δ.dim → ℂ)) : U t ∈ W := by
    induction t using TensorProduct.induction_on with
    | zero => simpa only [map_zero] using W.zero_mem
    | tmul X u => rw [hU]; exact hΔ X (a u) (hLowestMap a u)
    | add x y hx hy => simpa only [map_add] using W.add_mem hx hy
  refine ⟨D, ⟨hm, fun v ↦ D.selectedLowestMultiplicity v (hm v)⟩,
    D.detectingDimension, ?_, hDual, ?_, ?_⟩
  · intro v
    let Q := Representations.intertwinerImage (D.long v)
    let Hq := movingSignPairForm Q (F v) (hFReal v)
    have hdual := movingSign_hermitianDualIso Q Hq (hFnd v) (D.imageAdmissible v)
    obtain ⟨c, hc, hfull⟩ := hPullback v
    refine ⟨Hq, B v, hFnd v, hSep v, ?_, hdual, c, hc, hfull, ?_⟩
    · intro x hx hx₀
      rw [compactType_isotypic_eq_point_isotypic κ hκ δ Q.coaction] at hx
      exact hFpos v x hx hx₀
    · intro x y
      have hs (u : (D.selectedSource v).V) :
          Representations.linearMap (D.projection v) (Representations.linearMap (D.inclusion v) u) = u :=
        LinearMap.congr_fun (congrArg Representations.linearMap (D.split v)) u
      simpa only [Hq, movingSignPairForm, MovingSignRayIntertwiners.quotient,
        MovingSignRayIntertwiners.fullLong, Representations.linearMap_smul, Representations.linearMap_comp,
        LinearMap.comp_apply, LinearMap.smul_apply, hs, map_smul] using
        hfull (Representations.linearMap (D.inclusion v) x) (Representations.linearMap (D.inclusion v) y)
  · refine ⟨{
      reference := X₀
      transport := E
      compactTransport := hE
      selectedTransport := E'
      selectedCompactTransport := hE'
      transport_inclusion := hSelected
      initialAction := π₀
      direction := Δ
      affine := hAff
      fibre := V
      evaluation := ev₀
      rayEvaluation := ev
      evaluationTransport := he
      splitFunctional := ζ
      sortingLevi := L
      splitFunctional_zero_on_derived := hCentral
      evaluatedDirection := hEval
      lowest := a
      directionOnLowest := U
      directionOnLowest_apply := hU
      detects := ?_ }⟩
    obtain ⟨x, hx, hxe⟩ := hDet
    exact ⟨x, hx, hU_mem x.val, hxe⟩
  refine D.residualSigns_of_affineAction (ρᵣ X₀) Eᵣ hK₀ π₀ Δ hAff N hLowest hStable
    pδ hsδ hpδ hiδᵣ pτ hsτ hpτ hiτᵣ
    Y₀ u w hSym hW F hFReal hFnd (fun v x y ↦ ?_)
  have hIso : δ.isotypic (S v).coaction =
      isotypic ((pointRepresentation δ.action).comp κ) (ρK (S v)) :=
    compactType_isotypic_eq_point_isotypic κ hκ δ (S v).coaction
  have hIso' : δ.isotypic (S v).coaction = isotypic (μ δ) (ρᵣ (S v)) :=
    compactType_isotypic_eq_point_isotypic ε hε δ (S v).coaction
  have hTransport (u : isotypic (μ δ) (ρᵣ X₀)) :
      E v u ∈ isotypic ((pointRepresentation δ.action).comp κ) (ρK (S v)) := by
    have hu : E v u ∈ isotypic (μ δ) (ρᵣ (S v)) :=
      intertwiner_mem_isotypic (μ δ) (Eᵣ v).toIntertwiningMap u.property
    exact hIso ▸ (hIso'.symm ▸ hu)
  exact (hFn v ⟨E v x, hTransport x⟩ ⟨E v y, hTransport y⟩).trans (hForm v x y)

end HaarDeformation

end ClassicalFPP.SectionFour
