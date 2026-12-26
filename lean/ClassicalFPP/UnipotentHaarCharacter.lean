import LanglandsLean.RepresentationTheory.RealCoveringGroups.UnipotentRealExponential
import ClassicalFPP.HaarGlobalCoordinates
import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar

/-! The modulus of an automorphism of a real unipotent group. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Scheme Opposite TauCeti
open Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

local notation "S" => Spec (CommRingCat.of ℝ)
local notation "pt" => specOver ℝ ℝ
local notation "Model" Q:arg => (Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)
local notation "Chart" Q:arg => 𝓘(ℝ, Model Q)

attribute [local instance] Langlands.AlgebraicGeometry.originalCompactComponentsOver
  expCoordGrpObj expCoordTopology expCoordSmooth expCoordCharts expCoordLieGroup expCoordT2
  expCoordAlgebraicGroup

open MeasureTheory
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- On the original real points of a smooth unipotent algebraic group,
a smooth group automorphism scales a left Haar measure on image sets
by the absolute determinant of its Lie differential.
-/
theorem exists_haar_unipotent_automorphism_scaling
    {G : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom]
    (hG : Langlands.ReductiveGroups.IsUnipotentAlgebraicGroup ℝ G.X.left)
    {n : ℕ} (f : G ⟶ GeneralLinear.groupScheme ℝ n) [IsClosedImmersion f.hom.hom.left]
    [MeasurableSpace (pt ⟶ G.X)] [BorelSpace (pt ⟶ G.X)]
    (mE : Measure (Model G)) [mE.IsAddHaarMeasure] :
    ∃ ν : Measure (pt ⟶ G.X), ν.IsHaarMeasure ∧
      ∀ (a : (pt ⟶ G.X) ≃* (pt ⟶ G.X))
        (_ : ContMDiff (Chart G) (Chart G) ∞ a)
        (_ : ContMDiff (Chart G) (Chart G) ∞ a.symm)
        (s : Set (pt ⟶ G.X)), MeasurableSet s →
          ν (a '' s) = ENNReal.ofReal
            |(LieGroups.homLieDifferential (I := Chart G) (J := Chart G) a.toMonoidHom).det| * ν s := by
  obtain ⟨log, hs, hleft, hright⟩ := exists_smooth_logarithm_of_unipotent hG f
  let : IsTopologicalGroup (pt ⟶ G.X) := realPoints_isTopologicalGroup (G := G.X.left)
  let exp : Model G → (pt ⟶ G.X) := fun x ↦ lieGroupExp (I := Chart G) x
  have hExp : ContMDiff 𝓘(ℝ, Model G) (Chart G) ∞ exp := contMDiff_lieGroupExp
  let e : Model G ≃ₜ (pt ⟶ G.X) :=
    ⟨⟨exp, log, hleft, hright⟩, hExp.continuous, hs.continuous⟩
  have he : e 0 = 1 := lieGroupExp_zero
  have hfst : ContDiff ℝ ∞ (Prod.fst : Model G × Model G → Model G) := contDiff_fst
  have hsnd : ContDiff ℝ ∞ (Prod.snd : Model G × Model G → Model G) := contDiff_snd
  have hmul : ContDiff ℝ ∞ (fun p : Model G × Model G ↦ e.symm (e p.1 * e p.2)) :=
    (hs.comp ((hExp.comp hfst.contMDiff).mul (hExp.comp hsnd.contMDiff))).contDiff
  obtain ⟨ν, hν, hscale⟩ := exists_haar_with_linearized_automorphism_scaling mE e he hmul
  refine ⟨ν, hν, ?_⟩
  intro a ha hi s hmeas
  let T : Model G ≃L[ℝ] Model G := LieGroups.equivLieDifferential (I := Chart G) (J := Chart G) a ha hi
  have hT (x : Model G) : a (e x) = e (T x) :=
    lieGroupExp_naturality a.toMonoidHom ha x
  exact hscale a T hT s hmeas

set_option backward.isDefEq.respectTransparency false in
private theorem mulEquivHaarChar_eq_of_image_scaling
    {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
    (ν : Measure H) [ν.IsHaarMeasure] [ν.Regular] (a : H ≃ₜ* H) (c : ℝ≥0∞)
    (h : ∀ s : Set H, MeasurableSet s → ν (a '' s) = c * ν s) :
    (mulEquivHaarChar a : ℝ≥0∞) = c := by
  obtain ⟨K, hK, hKm⟩ := exists_compact_mem_nhds (1 : H)
  have hp : ν K ≠ 0 := (Measure.measure_pos_of_mem_nhds ν hKm).ne'
  have hfin : ν K ≠ (⊤ : ℝ≥0∞) := hK.measure_lt_top.ne
  have he := mulEquivHaarChar_smul_preimage ν (X := a '' K) a
  rw [Set.preimage_image_eq _ a.injective, h K hK.isClosed.measurableSet] at he
  exact (ENNReal.mul_left_inj hp hfin).mp he

section HaarCharacter

local instance expCoordTopologicalGroup (Q : Grp (Over S)) [IsAffine Q.X.left] :
    IsTopologicalGroup (pt ⟶ Q.X) := realPoints_isTopologicalGroup (G := Q.X.left)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- The Haar character of a smooth automorphism of the original real points
of a unipotent algebraic group is the absolute determinant of its real Lie
differential.
-/
theorem unipotent_mulEquivHaarChar_eq_abs_det
    {G : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom]
    (hG : Langlands.ReductiveGroups.IsUnipotentAlgebraicGroup ℝ G.X.left)
    {n : ℕ} (f : G ⟶ GeneralLinear.groupScheme ℝ n) [IsClosedImmersion f.hom.hom.left]
    [MeasurableSpace (pt ⟶ G.X)] [BorelSpace (pt ⟶ G.X)]
    [LocallyCompactSpace (pt ⟶ G.X)] [SecondCountableTopology (pt ⟶ G.X)]
    (mE : Measure (Model G)) [mE.IsAddHaarMeasure]
    (a : (pt ⟶ G.X) ≃ₜ* (pt ⟶ G.X))
    (ha : ContMDiff (Chart G) (Chart G) ∞ a)
    (hi : ContMDiff (Chart G) (Chart G) ∞ a.symm) :
    (mulEquivHaarChar a : ℝ≥0∞) = ENNReal.ofReal
      |(LieGroups.homLieDifferential (I := Chart G) (J := Chart G) a.toMulEquiv.toMonoidHom).det| := by
  obtain ⟨ν, hν, hs⟩ := exists_haar_unipotent_automorphism_scaling hG f mE
  let : ν.IsHaarMeasure := hν
  let : ν.Regular := inferInstance
  exact mulEquivHaarChar_eq_of_image_scaling ν a _ (hs a.toMulEquiv ha hi)

end HaarCharacter
end Langlands.RealCoveringGroups
