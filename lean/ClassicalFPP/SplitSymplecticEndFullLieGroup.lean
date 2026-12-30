import SharedGK.Modules.Basic
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SymplecticSchemeRealPoints
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SymplecticSchemeSmooth
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringSubgroupLieStructure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealPointsAtlas

/-!
# The real symplectic group as a Lie group

The real points of the smooth symplectic group scheme have a Lie group
structure. Transporting it along the established matrix-group homeomorphism
gives a Lie group structure on the original real symplectic matrix group.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Scheme
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups
open Langlands.RealCoveringGroups
open scoped CategoryTheory.MonObj ContDiff Manifold

/-- The original real symplectic matrix group has a compatible Lie group
structure for every rank. -/
theorem exists_real_symplectic_lie_group (r : ℕ) :
    ∃ d : ℕ, ∃ c : ChartedSpace (Fin d → ℝ) (Matrix.symplecticGroup (Fin r) ℝ),
      letI := c
      LieGroup 𝓘(ℝ, Fin d → ℝ) ∞ (Matrix.symplecticGroup (Fin r) ℝ) := by
  let G := symplecticGroupScheme ℝ r
  let Q := specOver ℝ ℝ ⟶ G.X
  let Sp := Matrix.symplecticGroup (Fin r) ℝ
  let : G.X.left.Over (Spec (CommRingCat.of ℝ)) := ⟨G.X.hom⟩
  let : GrpObj (Scheme.asOver G.X.left (Spec (CommRingCat.of ℝ))) := G.grp
  let : Smooth G.X.hom := symplecticGroupScheme_smooth ℝ r
  let : Smooth (G.X.left ↘ Spec (CommRingCat.of ℝ)) :=
    (show Smooth G.X.hom from symplecticGroupScheme_smooth ℝ r)
  let : TopologicalSpace Q := realPointsTopology G.X.left
  let : ChartedSpace (Fin (realPointsDimension G.X.left) → ℝ) Q :=
    realPointsChartedSpace G.X.left
  let : LieGroup 𝓘(ℝ, Fin (realPointsDimension G.X.left) → ℝ) ∞ Q :=
    realPoints_lieGroup G.X.left
  obtain ⟨e⟩ := nonempty_symplecticGroupScheme_realPoints_mulHomeomorph r
  let : IsTopologicalGroup Q := realPoints_isTopologicalGroup (G := G.X.left)
  let : IsTopologicalGroup Sp :=
    e.symm.toHomeomorph.isInducing.topologicalGroup e.symm.toMonoidHom
  let q : Sp →* Q := e.symm.toMonoidHom
  have hq : IsLocalHomeomorph q := e.symm.isLocalHomeomorph
  let c := localHomeomorphPullbackChartedSpace
    (V := Fin (realPointsDimension G.X.left) → ℝ) hq
  let h : letI := c
      LieGroup 𝓘(ℝ, Fin (realPointsDimension G.X.left) → ℝ) ∞ Sp :=
    localHomeomorphPullback_lieGroup q hq
  exact ⟨realPointsDimension G.X.left, c, h⟩
