import ClassicalFPP.GradedNilradicalThresholdComparison
import ClassicalFPP.GradedNilradicalDifferentialSquare
import ClassicalFPP.CompactNilradicalRationalDifferential
import ClassicalFPP.FiniteThresholdExactness

noncomputable section

-- These cochain types are expensive to traverse when Lean collects suggestion statistics.
run_cmd Lean.modifyEnv fun env ↦
  (["quotient_cycle", "gradedMultiplicityMap_square_zero", "threshold_correction",
    "exists_threshold_primitive_lift", "gradedMultiplicity_sub_d_apply",
    "gradedNilradicalMultiplicityExact_of_thresholdQuotients"] : List String).foldl (fun env name ↦
      Lean.LibrarySuggestions.nameDenyListExt.addEntry env name) env

open CategoryTheory ClassicalFPP.LieCochain ClassicalFPP.RationalComodule
open Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct

set_option quotPrecheck false
set_option Elab.async false
-- Checking section-variable occurrences traverses each expanded coefficient space repeatedly.
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.ProperThetaStableParabolic

universe u v

variable {A₀ B g₀ : Type u} {U : Type v} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hB : AlgebraicPointsSeparate B) (X : Representations.{u} Q.ambientPair)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
  [AddCommGroup U] [Module ℂ U] [TauCeti.Comodule ℂ B U] [FiniteDimensional ℂ U]

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "N" => P.k.comap Q.u.incl
local notation "L" => Q.transverseExteriorDualRealDegrees
local notation "F" => Q.gradedNilradicalThresholdFiltration hB X hC (U := U)
local notation "G" => Q.gradedNilradicalMultiplicity hB X hC U
local notation "cG" => Q.gradedNilradicalCochainCoaction hB X hC
local notation "cN" => Q.compactRadicalComodule hC hB
local notation "Fs" => Q.filteredExteriorSubspace hB hC
local notation "Hs" => Q.filteredExteriorHigher hB hC
local notation "I" => Q.filteredMixedCochainInclusion X hB hC
local notation "J" => Q.filteredMixedCochainQuotient X hB hC
local notation "cF" => fun a r s ↦ cochainComodule (V := (Fs r s) ⊗[ℂ] X.V) cN (Q.filteredMixedTensorCoaction X hB hC r s) hB a
local notation "cQ" => fun a r s ↦ cochainComodule (V := ((Fs r s) ⧸ (Hs r s)) ⊗[ℂ] X.V) cN (Q.filteredMixedQuotientCoaction X hB hC r s) hB a
local notation "d" => Q.gradedNilradicalDifferential hB X hC
local notation "br" => (LieAlgebra.ad ℂ N).toLinearMap
local notation "actF" => Q.filteredMixedCoefficientAction X hB hC
local notation "S" => fun r s ↦ ((Fs r s) ⧸ (Hs r s))
local notation "cS" => Q.transverseExteriorDualGradeCoaction hB hC
local notation:max "actQ" r:arg s:arg =>
  ((LinearMap.lTensorHom (S r s)).comp (X.action.comp (Q.u.incl.comp (N).incl)).toLinearMap)
local notation:max "CF" a:arg r:arg s:arg => Cochain N ((Fs r s) ⊗[ℂ] X.V) a
local notation:max "CQ" a:arg r:arg s:arg => Cochain N ((S r s) ⊗[ℂ] X.V) a
local notation:max "CG" a:arg r:arg =>
  Cochain N ((⋀[ℂ]^r (Q.u ⧸ (N).toSubmodule)) →ₗ[ℂ] X.V) a

private abbrev restrictAmbientCompactLie : Representations.{u} (Q.compactLieAtLeviGroup hC) :=
  (Representations.restrictLieFunctor P.k.incl (Q.compactLieAtLeviGroup_inclusion hC)
    (Q.compactLieAtLeviGroup_adjoint hC)).obj X

local notation "Y" => Q.restrictAmbientCompactLie X hC

local notation "dG" => Q.gradedMultiplicityDifferential hB X hC (U := U)

private local instance (a r : ℕ) : AddCommGroup (G a r) :=
  Module.addCommMonoidToAddCommGroup ℂ

/-- A filtered cochain whose image is a cycle remains a cycle in the quotient. -/
theorem quotient_cycle (a r : ℕ) (s : ℝ)
    (z : Cochain N ((Fs r s) ⊗[ℂ] X.V) a) (hz : d a r (I a r s z) = 0) :
    differential (actQ r s) br a (J a r s z) = 0 := by
  let _ := cF (a + 1) r s
  let _ := cQ (a + 1) r s
  let _ := cG (a + 1) r
  have hi := Q.filteredMixedCochainInclusion_d X hB hC a r s z
  have hq := Q.filteredMixedCochainQuotient_d X hB hC a r s z
  have hF := Q.filteredMixedCochainInclusion_injective X hB hC (a + 1) r s
    (hi.trans (hz.trans (map_zero (I (a + 1) r s).toLinearMap).symm))
  exact hq.symm.trans ((congrArg (J (a + 1) r s) hF).trans
    (map_zero (J (a + 1) r s).toLinearMap))

/-- The differential induced on each graded multiplicity space has square zero. -/
theorem gradedMultiplicityMap_square_zero (a r : ℕ) :
    (dG (a + 1) r).comp (dG a r) = 0 := by
  let _ := cG a r
  let _ := cG (a + 1) r
  let _ := cG (a + 2) r
  apply LinearMap.ext
  intro f
  apply Hom.ext
  intro u
  exact LinearMap.congr_fun (Q.gradedNilradicalDifferential_square_zero hB X hC a r) (f u)

private theorem subtract_lift {E W H : Type*}
    [AddCommGroup E] [Module ℂ E] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup H] [Module ℂ H] (i : E →ₗ[ℂ] W) (q : E →ₗ[ℂ] H)
    (A : W → Prop) (h : ∀ z, q z = 0 → A (i z)) (g z : E) (y : W)
    (hz : i z = y) (hg : q z = q g) : A (i g - y) := by
  have hq : q (g - z) = 0 := (map_sub q g z).trans (sub_eq_zero.mpr hg.symm)
  rw [← hz, ← map_sub]
  exact h _ hq

/-- Correction of a lifted cycle by a primitive in one quotient. -/
theorem threshold_correction (a r : ℕ) (s : ℝ)
    (g : Cochain N ((Fs r s) ⊗[ℂ] X.V) (a + 1))
    (w : Cochain N ((Fs r s) ⊗[ℂ] X.V) a)
    (hw : differential (actQ r s) br a (J a r s w) = J (a + 1) r s g)
    (t : Fin (a + 1) → N) :
    (I (a + 1) r s g - d a r (I a r s w)) t ∈
      Q.gradedNilradicalThresholdCoefficient hB X hC r ((L r).filter (fun x ↦ s < x)) := by
  letI : AddCommGroup (CF (a + 1) r s) := Module.addCommMonoidToAddCommGroup ℂ
  letI : AddCommGroup (CQ (a + 1) r s) := Module.addCommMonoidToAddCommGroup ℂ
  let _ := cF (a + 1) r s
  let _ := cQ (a + 1) r s
  let _ := cG (a + 1) r
  exact subtract_lift (I (a + 1) r s).toLinearMap (J (a + 1) r s).toLinearMap
    (fun y ↦ y t ∈ Q.gradedNilradicalThresholdCoefficient hB X hC r
      ((L r).filter (fun x ↦ s < x)))
    (fun u hu ↦ Q.filteredMixedCochainInclusion_mem_strictThreshold hB X hC (a + 1) r s u hu t)
    g (differential (actF r s) br a w) (d a r (I a r s w))
    (Q.filteredMixedCochainInclusion_d X hB hC a r s w)
    ((Q.filteredMixedCochainQuotient_d X hB hC a r s w).trans hw)

section CompactCoefficient

variable {S₀ : Type u} [AddCommGroup S₀] [Module ℂ S₀] [TauCeti.Comodule ℂ B S₀]

local notation:max "C₀" a:arg => Cochain N (S₀ ⊗[ℂ] X.V) a
local notation "c₀" => fun a ↦
  let _ := X.coaction
  cochainComodule (V := S₀ ⊗[ℂ] X.V) cN (tensor ℂ B S₀ X.V) hB a
local notation "ρ₀" =>
  ((LinearMap.lTensorHom S₀).comp (X.action.comp (Q.u.incl.comp (N).incl)).toLinearMap)

private theorem restrictAmbientCompactLie_coaction :
    (Y).coaction = X.coaction :=
  Representations.inflate_coaction P.k.incl (Q.compactLieAtLeviGroup_inclusion hC)
    (Q.compactLieAtLeviGroup_adjoint hC) X

private theorem quotient_exact_succ (a : ℕ)
    (hex : Q.CompactNilradicalTensorMultiplicityExact hC hB («S» := S₀) Y U (a + 1)) :
    let _ := c₀ a
    let _ := c₀ (a + 1)
    ∀ f : Hom ℂ B U (C₀ (a + 1)),
      (∀ u, differential ρ₀ br (a + 1) (f u) = 0) →
      ∃ z : Hom ℂ B U (C₀ a), ∀ u, differential ρ₀ br a (z u) = f u := by
  rw [← Q.restrictAmbientCompactLie_coaction X hC]
  exact hex

private theorem quotient_exact_zero
    (hex : Q.CompactNilradicalTensorMultiplicityExact hC hB («S» := S₀) Y U 0) :
    let _ := c₀ 0
    ∀ f : Hom ℂ B U (C₀ 0),
      (∀ u, differential ρ₀ br 0 (f u) = 0) → f = 0 := by
  rw [← Q.restrictAmbientCompactLie_coaction X hC]
  exact hex

end CompactCoefficient

theorem exists_threshold_primitive_lift (hred : IsLinearlyReductive.{u} B)
    (a r : ℕ) (s : ℝ) (z : let _ := cQ a r s
      Hom ℂ B U (CQ a r s)) :
    let _ := cF a r s
    ∃ w : Hom ℂ B U (CF a r s), ∀ u, J a r s (w u) = z u := by
  letI : AddCommGroup (CF a r s) := Module.addCommMonoidToAddCommGroup ℂ
  letI : AddCommGroup (CQ a r s) := Module.addCommMonoidToAddCommGroup ℂ
  let _ := cF a r s
  let _ := cQ a r s
  let q : Hom ℂ B (CF a r s) (CQ a r s) := ⟨(J a r s).toLinearMap, (J a r s).map_coact⟩
  have hq : Function.Surjective q := Q.filteredMixedCochainQuotient_surjective X hB hC a r s
  have hlift := postcompose_surjective (U := U) hred q hq z
  obtain ⟨w, hw⟩ := hlift
  exact ⟨w, fun u ↦ DFunLike.congr_fun hw u⟩

/-- Evaluation commutes with subtraction of a coboundary on multiplicity spaces. -/
theorem gradedMultiplicity_sub_d_apply (a r : ℕ) (f : G (a + 1) r) (y : G a r) (u : U) :
    (f - dG a r y) u = f u - d a r (y u) := by
  let _ := cG (a + 1) r
  let ev : G (a + 1) r →ₗ[ℂ] CG (a + 1) r :=
    { toFun := fun h ↦ h u
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact map_sub ev f (dG a r y)

private theorem threshold_step_succ (hred : IsLinearlyReductive.{u} B) (a r : ℕ) (s : ℝ)
    (hex : let _ := cS r s
      Q.CompactNilradicalTensorMultiplicityExact hC hB («S» := S r s) Y U (a + 1))
    (f : G (a + 1) r) (hf : f ∈ F (a + 1) r ((L r).filter (fun x ↦ s ≤ x)))
    (hc : dG (a + 1) r f = 0) :
    ∃ y : G a r, f - dG a r y ∈ F (a + 1) r ((L r).filter (fun x ↦ s < x)) := by
  let _ := cG a r
  let _ := cG (a + 1) r
  let _ := cG (a + 2) r
  let _ := cF a r s
  let _ := cF (a + 1) r s
  let _ := cQ a r s
  let _ := cQ (a + 1) r s
  let _ := cS r s
  have hg₀ := Q.exists_filteredMixedCochainLift hB X hC (a + 1) r s f hf
  obtain ⟨g, hg⟩ := hg₀
  have hcyc (u : U) : differential (actQ r s) br (a + 1) (J (a + 1) r s (g u)) = 0 :=
    Q.quotient_cycle hB X hC (a + 1) r s (g u)
      ((congrArg (d (a + 1) r) (hg u)).trans (DFunLike.congr_fun hc u))
  have hz₀ := Q.quotient_exact_succ hB X hC (S₀ := S r s) a hex ((J (a + 1) r s).comp g) hcyc
  obtain ⟨z, hz⟩ := hz₀
  have hw₀ := Q.exists_threshold_primitive_lift hB X hC hred a r s z
  obtain ⟨w, hw⟩ := hw₀
  refine ⟨(I a r s).comp w, fun u t ↦ ?_⟩
  have hu : J a r s (w u) = z u := hw u
  have hsub := Q.gradedMultiplicity_sub_d_apply hB X hC a r f ((I a r s).comp w) u
  have hcorr := Q.threshold_correction hB X hC a r s (g u) (w u)
    ((congrArg (differential (actQ r s) br a) hu).trans (hz u)) t
  have he := (congrArg (fun y : CG (a + 1) r ↦ y - d a r (I a r s (w u))) (hg u)).trans hsub.symm
  exact (congrArg (fun y : CG (a + 1) r ↦ y t ∈
    Q.gradedNilradicalThresholdCoefficient hB X hC r ((L r).filter (fun x ↦ s < x))) he).mp hcorr

/-- Exactness in every quotient at a transverse spectral threshold implies
exactness of the rational graded multiplicity complex. -/
theorem gradedNilradicalMultiplicityExact_of_thresholdQuotients
    (hred : IsLinearlyReductive.{u} B) (a r : ℕ)
    (hex : ∀ s : ℝ, let _ := cS r s
      Q.CompactNilradicalTensorMultiplicityExact hC hB («S» := S r s) Y U a) :
    Q.GradedNilradicalMultiplicityExact hB X hC U a r := by
  classical
  cases a with
  | zero =>
    let _ := cG 0 r
    let _ := cG 1 r
    have h := exact_of_finite_thresholdFiltration (L r) (F 0 r)
      (Q.gradedNilradicalThresholdFiltration_top hB X hC 0 r)
      (Q.gradedNilradicalThresholdFiltration_bot hB X hC 0 r)
      (0 : ℂ →ₗ[ℂ] G 0 r) (dG 0 r) (LinearMap.comp_zero _) (by
        intro s hs f hf hc
        let _ := cF 0 r s
        let _ := cQ 0 r s
        let _ := cS r s
        have hlift := Q.exists_filteredMixedCochainLift hB X hC 0 r s f hf
        obtain ⟨g, hg⟩ := hlift
        have hq : (J 0 r s).comp g = 0 := by
          apply Q.quotient_exact_zero hB X hC (S₀ := S r s) (hex s) ((J 0 r s).comp g)
          intro u
          apply Q.quotient_cycle hB X hC 0 r s
          exact (congrArg (d 0 r) (hg u)).trans (DFunLike.congr_fun hc u)
        refine ⟨0, Submodule.sub_mem _ ?_ (Submodule.zero_mem _)⟩
        intro u v
        have hmem := Q.filteredMixedCochainInclusion_mem_strictThreshold hB X hC 0 r s (g u)
          (DFunLike.congr_fun hq u) v
        exact (congrArg (fun y : CG 0 r ↦ y v ∈
          Q.gradedNilradicalThresholdCoefficient hB X hC r ((L r).filter (fun x ↦ s < x)))
            (hg u)).mp hmem)
    change Function.Injective (dG 0 r)
    exact LinearMap.ker_eq_bot.mp ((LinearMap.exact_iff.mp h).trans LinearMap.range_zero)
  | succ a =>
    let _ := cG a r
    let _ := cG (a + 1) r
    let _ := cG (a + 2) r
    have h := exact_of_finite_thresholdFiltration (L r) (F (a + 1) r)
      (Q.gradedNilradicalThresholdFiltration_top hB X hC (a + 1) r)
      (Q.gradedNilradicalThresholdFiltration_bot hB X hC (a + 1) r)
      (dG a r) (dG (a + 1) r) (Q.gradedMultiplicityMap_square_zero hB X hC a r)
      (fun s _ ↦ Q.threshold_step_succ hB X hC hred a r s (hex s))
    change LinearMap.ker (dG (a + 1) r) ≤ LinearMap.range (dG a r)
    exact (LinearMap.exact_iff.mp h).le

end ClassicalFPP.ProperThetaStableParabolic
