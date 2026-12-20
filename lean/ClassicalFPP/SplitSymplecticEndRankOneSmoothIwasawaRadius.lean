import ClassicalFPP.SplitSymplecticEndRankOneLieGroup
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Smooth first-column norm in the rank-one Iwasawa decomposition

The squared first-column norm is strictly positive on the original real
special linear group. Its smoothness is the first step toward smooth
parabolic--compact factors for the original symplectic principal series.
-/

noncomputable section
open Langlands.RealCoveringGroups
open scoped Manifold ContDiff
set_option autoImplicit false

theorem sl2IwasawaRadius_sq_smooth :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ∞
      (fun g : RealCoveringGroup.RealSL 2 ↦ (g 0 0) ^ 2 + (g 1 0) ^ 2) := by
  exact ((contMDiff_sl2Entry 0 0).pow 2).add
    ((contMDiff_sl2Entry 1 0).pow 2)

theorem sl2IwasawaRadius_sq_pos (g : RealCoveringGroup.RealSL 2) :
    0 < (g 0 0) ^ 2 + (g 1 0) ^ 2 :=
  Real.sqrt_pos.mp (sl2IwasawaRadius_pos g)

theorem sl2IwasawaRadius_smooth :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ∞
      sl2IwasawaRadius := by
  have hs : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      Real.sqrt (Set.Ioi (0 : ℝ)) :=
    (ContDiffOn.sqrt contDiff_id.contDiffOn
      (fun x hx ↦ ne_of_gt hx)).contMDiffOn
  have h := hs.comp_contMDiff sl2IwasawaRadius_sq_smooth
    (fun g ↦ sl2IwasawaRadius_sq_pos g)
  change ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ∞
    (fun g : RealCoveringGroup.RealSL 2 ↦
      Real.sqrt ((g 0 0) ^ 2 + (g 1 0) ^ 2))
  simpa only [Function.comp_def] using h

theorem sl2IwasawaAngle_smooth :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 1) ∞
      sl2IwasawaAngle := by
  letI : Fact (Module.finrank ℝ ℂ = 1 + 1) :=
    Complex.finrank_real_complex_fact
  have hmul : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × ℝ ↦ p.1 * p.2) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact contDiff_mul.contMDiff
  have hi : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      Inv.inv (Set.Ioi (0 : ℝ)) :=
    (ContDiffOn.inv contDiff_id.contDiffOn
      (fun x hx ↦ ne_of_gt hx)).contMDiffOn
  have hr : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ∞
      (fun g : RealCoveringGroup.RealSL 2 ↦
        (sl2IwasawaRadius g)⁻¹) := by
    have h := hi.comp_contMDiff sl2IwasawaRadius_smooth
      (fun g ↦ sl2IwasawaRadius_pos g)
    simpa only [Function.comp_def] using h
  have ha : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ∞
      (fun g : RealCoveringGroup.RealSL 2 ↦
        g 0 0 / sl2IwasawaRadius g) :=
    by simpa only [Function.comp_def, div_eq_mul_inv] using
      (hmul.comp
        ((contMDiff_sl2Entry 0 0).prodMk hr))
  have hc : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ∞
      (fun g : RealCoveringGroup.RealSL 2 ↦
        g 1 0 / sl2IwasawaRadius g) :=
    by simpa only [Function.comp_def, div_eq_mul_inv] using
      (hmul.comp
        ((contMDiff_sl2Entry 1 0).prodMk hr))
  have hI : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞
      (fun t : ℝ ↦ Complex.I * (t : ℂ)) :=
    (contDiff_const.mul Complex.ofRealCLM.contDiff).contMDiff
  have hsub : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun p : ℂ × ℂ ↦ p.1 - p.2) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_fst.sub contDiff_snd).contMDiff
  have hz : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℂ) ∞
      (fun g : RealCoveringGroup.RealSL 2 ↦
        ((g 0 0 / sl2IwasawaRadius g : ℝ) : ℂ) -
          Complex.I * ((g 1 0 / sl2IwasawaRadius g : ℝ) : ℂ)) :=
    by simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      (hsub.comp
        ((Complex.ofRealCLM.contMDiff.comp ha).prodMk (hI.comp hc)))
  have hmem (g : RealCoveringGroup.RealSL 2) :
      (((g 0 0 / sl2IwasawaRadius g : ℝ) : ℂ) -
          Complex.I * ((g 1 0 / sl2IwasawaRadius g : ℝ) : ℂ)) ∈
        Metric.sphere (0 : ℂ) 1 :=
    (sl2IwasawaAngle g).property
  have hs := hz.codRestrict_sphere (n := 1) hmem
  exact hs

theorem sl2CircleRotation_smooth :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      sl2CircleRotation := by
  letI : Fact (Module.finrank ℝ ℂ = 1 + 1) :=
    Complex.finrank_real_complex_fact
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞
      (fun z : Circle ↦ (z : ℂ)) := contMDiff_coe_sphere
  have hre : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞
      (fun z : Circle ↦ (z : ℂ).re) :=
    Complex.reCLM.contMDiff.comp hcoe
  have him : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞
      (fun z : Circle ↦ (z : ℂ).im) :=
    Complex.imCLM.contMDiff.comp hcoe
  apply contMDiff_toRealSL_of_entries
  intro i j
  fin_cases i <;> fin_cases j
  · simpa [sl2CircleRotation] using hre
  · simpa [sl2CircleRotation] using him
  · simpa [sl2CircleRotation] using him.neg
  · simpa [sl2CircleRotation] using hre

theorem sl2IwasawaLogRadius_smooth :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ∞
      sl2IwasawaLogRadius := by
  have hl : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      Real.log (Set.Ioi (0 : ℝ)) :=
    (ContDiffOn.log contDiff_id.contDiffOn
      (fun x hx ↦ ne_of_gt hx)).contMDiffOn
  have h := hl.comp_contMDiff sl2IwasawaRadius_smooth
    (fun g ↦ sl2IwasawaRadius_pos g)
  change ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ∞
    (fun g : RealCoveringGroup.RealSL 2 ↦
      Real.log (sl2IwasawaRadius g))
  simpa only [Function.comp_def] using h

theorem sl2IwasawaUnipotentParameter_smooth :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ∞
      sl2IwasawaUnipotentParameter :=
  (contDiff_snd.comp contDiff_snd).contMDiff.comp contMDiff_sl2Coordinates

