import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.UnipotentMatrixRepresentation
import Mathlib.Algebra.Lie.AdjointAction.Basic
import TauCeti.Algebra.Lie.Basic

/-! Nilpotence of the adjoint action of the Lie algebra of a unipotent group. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Scheme Opposite TauCeti LieGroups
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups
open scoped TensorProduct BigOperators CategoryTheory.MonObj Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

local notation "S" => Spec (CommRingCat.of ℝ)
attribute [local instance] LieRing.ofAssociativeRing realPointsTopology realPoints_t2Space
  realPointsChartedSpace realPoints_lieGroup matrixRepresentationComplete matrixRepresentationAffine

variable (G : Scheme) [G.Over S] [IsAlgebraicGroup G S] [Smooth (G ↘ S)]
local notation "IG" => 𝓘(ℝ, Fin (realPointsDimension G) → ℝ)
local notation "Mat" n => Matrix (Fin n) (Fin n) ℝ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The differential image of a smooth unipotent algebraic group consists
of adjoint-nilpotent elements in the Lie algebra of its smooth target.
-/
theorem isNilpotent_ad_of_unipotent_realPointDifferential
    (H : Scheme) [H.Over S] [IsAlgebraicGroup H S] [IsAffine H] [Smooth (H ↘ S)]
    (hU : Langlands.ReductiveGroups.IsUnipotentAlgebraicGroup ℝ H)
    (f : H ⟶ G) [f.IsOver S] [IsMonHom (f.asOver S)]
    (v : GroupLieAlgebra 𝓘(ℝ, Fin (realPointsDimension H) → ℝ) (points ℝ H ℝ)) :
    IsNilpotent (LieAlgebra.ad ℝ (GroupLieAlgebra IG (points ℝ G ℝ))
      (LieGroups.homLieHom (realPointsMap f) (contMDiff_realPointsMap H f) v)) := by
  obtain ⟨n, j, hj⟩ := exists_closedImmersion_generalLinear (k := ℝ) G
  let : IsClosedImmersion j.hom.hom.left := hj
  let r := generalLinearRealPointHom G n j
  have hr : ContMDiff IG 𝓘(ℝ, Mat n) ∞ r := TauCeti.Lie.contMDiff_of_continuous_monoidHom r
    (continuous_generalLinearRealPointHom G n j)
  let q := (realPointsMap f : points ℝ H ℝ →* points ℝ G ℝ)
  have hq := contMDiff_realPointsMap H f
  let u : Grp.mk (H.asOver S) ⟶ GeneralLinear.groupScheme ℝ n := Grp.homMk (f.asOver S) ≫ j
  let s := generalLinearRealPointHom H n u
  have hs : s = r.comp q := by
    apply MonoidHom.ext
    intro p
    change GeneralLinear.schemePointsMulEquiv n ℝ (p ≫ u.hom.hom) =
      GeneralLinear.schemePointsMulEquiv n ℝ ((p ≫ f.asOver S) ≫ j.hom.hom)
    simp only [u, Grp.comp_hom_hom, Grp.homMk_hom_hom, Category.assoc]
  have hsmooth : ContMDiff 𝓘(ℝ, Fin (realPointsDimension H) → ℝ) 𝓘(ℝ, Mat n) ∞ s := by
    rw [hs]
    exact hr.comp hq
  let ρ := (LieGroups.unitsLieAlgebraEquiv (A := Mat n)).toLieHom.comp (LieGroups.homLieHom r hr)
  have hri : Function.Injective r := injective_generalLinearRealPointHom G n j
  let : Finite r.ker := by
    rw [r.ker_eq_bot_iff.mpr hri]
    infer_instance
  have hinj : Function.Injective ρ := (LieGroups.unitsLieAlgebraEquiv (A := Mat n)).injective.comp
    (injective_mfderiv_of_finite_ker r hr)
  let x := LieGroups.homLieHom q hq v
  have hn : IsNilpotent (ρ x) := by
    have hm := isNilpotent_generalLinear_dualNumber_matrix_snd_of_unipotent H hU u
      (realPointTangent H (1 : points ℝ H ℝ) v).val
    rw [← generalLinear_differential_eq_dualNumber_snd H u hsmooth v] at hm
    have hcomp : LieGroups.homLieHom s hsmooth =
        (LieGroups.homLieHom r hr).comp (LieGroups.homLieHom q hq) := by
      have hcongr (a b : points ℝ H ℝ →* (Mat n)ˣ)
          (ha : ContMDiff 𝓘(ℝ, Fin (realPointsDimension H) → ℝ) 𝓘(ℝ, Mat n) ∞ a)
          (hb : ContMDiff 𝓘(ℝ, Fin (realPointsDimension H) → ℝ) 𝓘(ℝ, Mat n) ∞ b)
          (hab : a = b) : LieGroups.homLieHom a ha = LieGroups.homLieHom b hb := by
        subst b
        rfl
      exact (hcongr s (r.comp q) hsmooth (hr.comp hq) hs).trans
        (LieGroups.homLieHom_comp q r hq hr)
    rw [hcomp] at hm
    exact hm
  obtain ⟨d, hd⟩ := LieAlgebra.ad_nilpotent_of_nilpotent (R := ℝ) hn
  refine ⟨d, LinearMap.ext fun y ↦ hinj ?_⟩
  change ρ (((LieAlgebra.ad ℝ _ x) ^ d) y) = ρ 0
  rw [ρ.map_ad_pow, hd, LinearMap.zero_apply, map_zero]

end Langlands.RealCoveringGroups
