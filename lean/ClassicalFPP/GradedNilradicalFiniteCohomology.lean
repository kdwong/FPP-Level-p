import ClassicalFPP.GradedNilradicalThresholdExactness
import ClassicalFPP.CompactNilradicalTensorMultiplicityCohomology
import ClassicalFPP.FilteredFiniteCohomology
import ClassicalFPP.HomAlongCoaction

noncomputable section

-- Omit large cochain types only from the optional library-suggestion statistics.
run_cmd Lean.modifyEnv fun env ↦
  (["weakThresholdLift_spec",
    "quotientCycle_boundary_correction",
    "finite_gradedMultiplicityCohomology_of_thresholdQuotients"] : List String).foldl (fun env name ↦
      Lean.LibrarySuggestions.nameDenyListExt.addEntry env name) env

set_option quotPrecheck false
set_option profiler.threshold 250
set_option Elab.async false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open CategoryTheory ClassicalFPP.LieCochain ClassicalFPP.RationalComodule
open Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ U : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup U] [Module ℂ U]
  [TauCeti.Comodule ℂ B U] [FiniteDimensional ℂ U]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hB : AlgebraicPointsSeparate B) (X : Representations.{u} Q.ambientPair)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))

local notation "N" => P.k.comap Q.u.incl
local notation "L" => Q.transverseExteriorDualRealDegrees
local notation "F" => Q.gradedNilradicalThresholdFiltration hB X hC (U := U)
local notation "G" => Q.gradedNilradicalMultiplicity hB X hC U
local notation "cG" => Q.gradedNilradicalCochainCoaction hB X hC
local notation "cN" => Q.compactRadicalComodule hC hB
local notation "Fs" => Q.filteredExteriorSubspace hB hC
local notation "Hs" => Q.filteredExteriorHigher hB hC
local notation "I" => Q.filteredMixedCochainInclusion X hB hC
local notation "q" => Q.filteredMixedCochainQuotient X hB hC
local notation "cF" => fun a r s ↦ cochainComodule (V := (Fs r s) ⊗[ℂ] X.V) cN
  (Q.filteredMixedTensorCoaction X hB hC r s) hB a
local notation "S" => fun r s ↦ ((Fs r s) ⧸ (Hs r s))
local notation "cS" => Q.transverseExteriorDualGradeCoaction hB hC
local notation "cQ" => fun a r s ↦ cochainComodule (V := (S r s) ⊗[ℂ] X.V) cN
  (Q.filteredMixedQuotientCoaction X hB hC r s) hB a
local notation "d" => Q.gradedNilradicalDifferential hB X hC
local notation:max "dQ" a:arg r:arg s:arg => differential
  ((LinearMap.lTensorHom (S r s)).comp (X.action.comp (Q.u.incl.comp (N).incl)).toLinearMap)
  (LieAlgebra.ad ℂ N).toLinearMap a
local notation "dG" => Q.gradedMultiplicityDifferential hB X hC (U := U)
local notation "bG" => Q.gradedMultiplicityIncoming hB X hC (U := U)
private abbrev thresholdCompactRestriction : Representations.{u} (Q.compactLieAtLeviGroup hC) :=
  (Representations.restrictLieFunctor P.k.incl (Q.compactLieAtLeviGroup_inclusion hC)
    (Q.compactLieAtLeviGroup_adjoint hC)).obj X

local notation "Y" => Q.thresholdCompactRestriction X hC
local notation:max "CG" a:arg r:arg =>
  Cochain N ((⋀[ℂ]^r (Q.u ⧸ (N).toSubmodule)) →ₗ[ℂ] X.V) a

private abbrev thresholdQuotientMultiplicity (a r : ℕ) (s : ℝ) :=
  let _ := cS r s
  Q.compactNilradicalTensorMultiplicity hC hB (Y) U (S r s) a

local notation "M" => Q.thresholdQuotientMultiplicity hB X hC (U := U)

private abbrev thresholdQuotientDifferential (a r : ℕ) (s : ℝ) :
    M a r s →ₗ[ℂ] M (a + 1) r s :=
  let _ := cS r s
  Q.compactNilradicalTensorMultiplicityDifferential hC hB (Y) (U := U) («S» := S r s) a

private abbrev thresholdQuotientIncoming (a r : ℕ) (s : ℝ) :
    M (a - 1) r s →ₗ[ℂ] M a r s :=
  let _ := cS r s
  Q.compactNilradicalTensorMultiplicityIncoming hC hB (Y) (U := U) («S» := S r s) a

private local instance (a r : ℕ) : AddCommGroup (G a r) :=
  Module.addCommMonoidToAddCommGroup ℂ

private abbrev filteredGradedCycles (a r : ℕ) (s : ℝ) :=
  thresholdCycles (dG a r) (F a r) ((L r).filter (s ≤ ·))

local notation "dq" => Q.thresholdQuotientDifferential hB X hC (U := U)
local notation "bq" => Q.thresholdQuotientIncoming hB X hC (U := U)
local notation "Z" => Q.filteredGradedCycles hB X hC (U := U)

private local instance (a r : ℕ) (s : ℝ) : AddCommGroup (M a r s) :=
  Module.addCommMonoidToAddCommGroup ℂ

/-- Postcomposition on cochains uses only their additive monoid structure. -/
private def cochainPostcomposeLinear
    {E₁ E₂ : Type u} [AddCommMonoid E₁] [AddCommMonoid E₂] [Module ℂ E₁] [Module ℂ E₂]
    [TauCeti.Comodule ℂ B E₁] [TauCeti.Comodule ℂ B E₂]
    (i : Hom ℂ B E₁ E₂) : Hom ℂ B U E₁ →ₗ[ℂ] Hom ℂ B U E₂ where
  toFun f := i.comp f
  map_add' f g := Hom.comp_add i f g
  map_smul' c f := Hom.comp_smul c i f

/-- A linear family taking values in an embedded subcomodule lifts linearly.
The source is a subspace of a subspace, as for filtered cocycles. -/
private theorem lift_family_in_subcomodule
    {E₁ E₂ : Type u} [AddCommMonoid E₁] [AddCommMonoid E₂] [Module ℂ E₁] [Module ℂ E₂]
    [TauCeti.Comodule ℂ B E₁] [TauCeti.Comodule ℂ B E₂]
    (i : Hom ℂ B E₁ E₂) (hi : Function.Injective i)
    {K : Submodule ℂ (Hom ℂ B U E₂)} (W : Submodule ℂ K)
    (h : ∀ w : W, ∃ g : Hom ℂ B U E₁, ∀ u, i (g u) = w.val.val u) :
    ∃ L₀ : W →ₗ[ℂ] Hom ℂ B U E₁, ∀ (w : W) (u : U), i (L₀ w u) = w.val.val u := by
  let f := cochainPostcomposeLinear (U := U) i
  have hf : Function.Injective f :=
    fun _ _ he ↦ Hom.ext fun u ↦ hi (DFunLike.congr_fun he u)
  let e := LinearEquiv.ofInjective f hf
  let z : W →ₗ[ℂ] Hom ℂ B U E₂ := K.subtype.comp W.subtype
  have hz (w : W) : z w ∈ f.range := by
    obtain ⟨g, hg⟩ := h w
    exact ⟨g, Hom.ext hg⟩
  refine ⟨e.symm.toLinearMap.comp (z.codRestrict f.range hz), fun w u ↦ ?_⟩
  have hw : f (e.symm ⟨z w, hz w⟩) = z w :=
    congrArg Subtype.val (e.apply_symm_apply ⟨z w, hz w⟩)
  exact DFunLike.congr_fun hw u

private theorem exists_weakThresholdLift (a r : ℕ) (s : ℝ) :
    let _ := cF a r s
    ∃ l : Z a r s →ₗ[ℂ] Hom ℂ B U (Cochain N ((Fs r s) ⊗[ℂ] X.V) a),
      ∀ (z : Z a r s) (u : U), I a r s (l z u) = z.val.val u := by
  let _ := cF a r s
  let _ := cG a r
  exact lift_family_in_subcomodule (U := U) (I a r s)
    (Q.filteredMixedCochainInclusion_injective X hB hC a r s) (K := (dG a r).ker) (Z a r s)
    (fun z ↦ Q.exists_filteredMixedCochainLift hB X hC a r s z.val.val z.property)

private def weakThresholdLift (a r : ℕ) (s : ℝ) :
    let _ := cF a r s
    Z a r s →ₗ[ℂ] Hom ℂ B U (Cochain N ((Fs r s) ⊗[ℂ] X.V) a) :=
  (Q.exists_weakThresholdLift hB X hC (U := U) a r s).choose

local notation "liftW" => Q.weakThresholdLift hB X hC (U := U)

private theorem weakThresholdLift_spec (a r : ℕ) (s : ℝ) (z : Z a r s) (u : U) :
    I a r s (liftW a r s z u) = z.val.val u :=
  (Q.exists_weakThresholdLift hB X hC (U := U) a r s).choose_spec z u

/-- Changing the coaction of a cochain space leaves the underlying linear maps
unchanged. The additive group structure is induced by the complex scalars. -/
private abbrev cochainHomTransport {W : Type u} [AddCommMonoid W] [Module ℂ W]
    {c c' : TauCeti.Comodule ℂ B W} (h : c = c') :
    (let _ := c; Hom ℂ B U W) ≃ₗ[ℂ] (let _ := c'; Hom ℂ B U W) := by
  letI : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℂ
  exact homAlongCoaction (U := U) (V := W) (Eq.refl (inferInstance : TauCeti.Comodule ℂ B U)) h

/-- Restriction to the compact Lie algebra leaves the rational Levi action
unchanged. On cochains this identifies the multiplicity space of the
spectral quotient with that of the restricted coefficient. -/
private abbrev thresholdQuotientTransport (a r : ℕ) (s : ℝ) :
    (let _ := cQ a r s
     Hom ℂ B U (Cochain N ((S r s) ⊗[ℂ] X.V) a)) ≃ₗ[ℂ] M a r s := by
  let _ := cS r s
  have hY : (Y).coaction = X.coaction :=
    Representations.inflate_coaction P.k.incl (Q.compactLieAtLeviGroup_inclusion hC)
      (Q.compactLieAtLeviGroup_adjoint hC) X
  have e : Representations.tensorCoefficientCochainCoaction hB cN
      («S» := S r s) (Y) a = cQ a r s :=
    congrArg (fun c : TauCeti.Comodule ℂ B X.V ↦
      let _ := c
      cochainComodule (V := (S r s) ⊗[ℂ] X.V) cN (tensor ℂ B (S r s) X.V) hB a) hY
  exact cochainHomTransport (U := U) (W := Cochain N ((S r s) ⊗[ℂ] X.V) a) e.symm

local notation "trQ" => Q.thresholdQuotientTransport hB X hC (U := U)

private def quotientCycle (a r : ℕ) (s : ℝ) : Z a r s →ₗ[ℂ] (dq a r s).ker := by
  let _ := cF a r s
  let _ := cQ a r s
  let _ := cS r s
  let _ := Representations.tensorCoefficientCochainCoaction hB cN («S» := S r s) (Y) (a + 1)
  let _ := cG a r
  let _ := cG (a + 1) r
  let m : Z a r s →ₗ[ℂ] M a r s := (trQ a r s).toLinearMap.comp
    ((cochainPostcomposeLinear (U := U) (q a r s)).comp (liftW a r s))
  refine m.codRestrict (dq a r s).ker ?_
  intro z
  change dq a r s (m z) = 0
  apply Hom.ext
  intro u
  have hcycle : dG a r z.val.val = 0 := z.val.property
  have hz : d a r (z.val.val u) = 0 := DFunLike.congr_fun hcycle u
  exact Q.quotient_cycle hB X hC a r s (liftW a r s z u)
    ((congrArg (d a r) (Q.weakThresholdLift_spec hB X hC a r s z u)).trans hz)

local notation "compQ" => Q.quotientCycle hB X hC (U := U)

private theorem quotientCycle_boundary_correction (hred : IsLinearlyReductive.{u} B)
    (a r : ℕ) (s : ℝ) (z : Z a r s)
    (hz : (compQ a r s z).val ∈ (bq a r s).range) :
    ∃ v : G (a - 1) r, z.val.val - bG r a v ∈ F a r ((L r).filter (s < ·)) := by
  cases a with
  | zero =>
      let _ := cF 0 r s
      let _ := cQ 0 r s
      let _ := cS r s
      let _ := cG 0 r
      obtain ⟨_, hf⟩ := hz
      have hq : (compQ 0 r s z).val = 0 := hf.symm
      refine ⟨0, Submodule.sub_mem _ ?_ (Submodule.zero_mem _)⟩
      intro u t
      have hmem := Q.filteredMixedCochainInclusion_mem_strictThreshold hB X hC 0 r s
        (liftW 0 r s z u) (DFunLike.congr_fun hq u) t
      exact (congrArg (fun y : CG 0 r ↦ y t ∈
          Q.gradedNilradicalThresholdCoefficient hB X hC r ((L r).filter (s < ·)))
        (Q.weakThresholdLift_spec hB X hC 0 r s z u)).mp hmem
  | succ a =>
      let _ := cF a r s
      let _ := cF (a + 1) r s
      let _ := cQ a r s
      let _ := cQ (a + 1) r s
      let _ := cS r s
      let _ := cG a r
      let _ := cG (a + 1) r
      obtain ⟨p, hp⟩ := hz
      have hlift := Q.exists_threshold_primitive_lift hB X hC hred a r s
        ((trQ a r s).symm p)
      obtain ⟨v, hv⟩ := hlift
      refine ⟨(I a r s).comp v, fun u t ↦ ?_⟩
      have hqz : dQ a r s (p u) = q (a + 1) r s (liftW (a + 1) r s z u) :=
        DFunLike.congr_fun hp u
      have hqv : q a r s (v u) = p u := hv u
      have hsub := Q.gradedMultiplicity_sub_d_apply hB X hC a r z.val.val ((I a r s).comp v) u
      have hmem := Q.threshold_correction hB X hC a r s (liftW (a + 1) r s z u) (v u)
        ((congrArg (dQ a r s) hqv).trans hqz) t
      have he := (congrArg (fun y : CG (a + 1) r ↦ y - d a r (I a r s (v u)))
        (Q.weakThresholdLift_spec hB X hC (a + 1) r s z u)).trans hsub.symm
      exact (congrArg (fun y : CG (a + 1) r ↦ y t ∈
          Q.gradedNilradicalThresholdCoefficient hB X hC r ((L r).filter (s < ·))) he).mp hmem

/-- If a family of cycles is zero in cohomology at a point, its value
there belongs to the image of the incoming differential. -/
private theorem cycle_mem_range_of_class_zero
    {E₀ E₁ E₂ W : Type*} [AddCommGroup E₀] [Module ℂ E₀]
    [AddCommGroup E₁] [Module ℂ E₁] [AddCommGroup E₂] [Module ℂ E₂]
    [AddCommMonoid W] [Module ℂ W]
    (b : E₀ →ₗ[ℂ] E₁) (d₀ : E₁ →ₗ[ℂ] E₂) (f : W →ₗ[ℂ] d₀.ker) (x : W)
    (h : ((b.range.comap d₀.ker.subtype).mkQ.comp f) x = 0) :
    (f x).val ∈ b.range :=
  (Submodule.Quotient.mk_eq_zero (b.range.comap d₀.ker.subtype)).mp h

set_option maxHeartbeats 1500000 in
/-- Finiteness after taking the transverse spectral quotients implies
finiteness of the corresponding compact cochain cohomology. -/
theorem finite_gradedMultiplicityCohomology_of_thresholdQuotients
    (hred : IsLinearlyReductive.{u} B) (a r : ℕ)
    (hfinite : ∀ s : ℝ, Module.Finite ℂ (linearCohomology (bq a r s) (dq a r s))) :
    Module.Finite ℂ (linearCohomology (bG r a) (dG a r)) := by
  have hzero : (dG a r).comp (bG r a) = 0 := by
    cases a with
    | zero => exact LinearMap.comp_zero _
    | succ a => exact Q.gradedMultiplicityMap_square_zero hB X hC a r
  let Cq (s : ℝ) := linearCohomology (bq a r s) (dq a r s)
  let π (s : ℝ) : Z a r s →ₗ[ℂ] Cq s :=
    (((bq a r s).range.comap (dq a r s).ker.subtype).mkQ).comp (compQ a r s)
  refine finite_linearCohomology_of_finiteThresholdComparisons (bG r a) (dG a r) (L r)
    (F a r) hzero (Q.gradedNilradicalThresholdFiltration_top hB X hC a r)
    (Q.gradedNilradicalThresholdFiltration_bot hB X hC a r) π ?_ ?_
  · intro s _
    letI : Module.Finite ℂ (Cq s) := hfinite s
    exact Module.Finite.of_injective (π s).range.subtype Subtype.val_injective
  · intro s _ z hz
    exact Q.quotientCycle_boundary_correction hB X hC hred a r s z
      (cycle_mem_range_of_class_zero (bq a r s) (dq a r s) (compQ a r s) z hz)

end ClassicalFPP.ProperThetaStableParabolic
