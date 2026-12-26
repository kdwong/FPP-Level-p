import ClassicalFPP.SectionSixCoordinateReflections

/-! The coroot functionals determined by the actual finite root set. -/

noncomputable section
open Module Langlands.RootData
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

variable {ι I V N : Type*} [Finite ι] [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module ℝ V] [AddCommGroup N] [Module ℝ N]

theorem corootFunctional_eq_of_preserving_reflection (P : RootPairing ι ℝ V N)
    [P.IsRootSystem] (α : ι) (f : Module.Dual ℝ V) (hf : f (P.root α) = 2)
    (hpres : Set.MapsTo (Module.preReflection (P.root α) f) (Set.range P.root) (Set.range P.root)) :
    P.coroot' α = f := by
  apply Module.Dual.eq_of_preReflection_mapsTo (Set.finite_range P.root)
    RootPairing.IsRootSystem.span_root_eq_top
  · exact P.coroot_root_two α
  · exact P.mapsTo_reflection_root α
  · exact hf
  · exact hpres

theorem typeB_short_corootFunctional (P : RootPairing ι ℝ V N) [P.IsRootSystem]
    (e : Basis I ℝ V) (he : Set.range P.root = rootSetB e)
    (α : ι) (i : I) (hα : P.root α = e i) : P.coroot' α = 2 • e.coord i := by
  apply corootFunctional_eq_of_preserving_reflection P α
  · simp [hα, Basis.coord_apply, Finsupp.single_apply]
  · rw [hα, he]
    exact coordinate_short_reflection_preserves_B e i

theorem typeB_difference_corootFunctional (P : RootPairing ι ℝ V N) [P.IsRootSystem]
    (e : Basis I ℝ V) (he : Set.range P.root = rootSetB e)
    (α : ι) (i j : I) (hij : i ≠ j) (hα : P.root α = e i - e j) :
    P.coroot' α = e.coord i - e.coord j := by
  apply corootFunctional_eq_of_preserving_reflection P α
  · norm_num [hα, Basis.coord_apply, Finsupp.single_apply, hij, hij.symm]
  · rw [hα, he]
    exact coordinate_difference_reflection_preserves_B e i j hij

theorem typeB_sum_corootFunctional (P : RootPairing ι ℝ V N) [P.IsRootSystem]
    (e : Basis I ℝ V) (he : Set.range P.root = rootSetB e)
    (α : ι) (i j : I) (hij : i ≠ j) (hα : P.root α = e i + e j) :
    P.coroot' α = e.coord i + e.coord j := by
  apply corootFunctional_eq_of_preserving_reflection P α
  · norm_num [hα, Basis.coord_apply, Finsupp.single_apply, hij, hij.symm]
  · rw [hα, he]
    exact coordinate_sum_reflection_preserves_B e i j hij

theorem typeD_difference_corootFunctional (P : RootPairing ι ℝ V N) [P.IsRootSystem]
    (e : Basis I ℝ V) (he : Set.range P.root = rootSetD e)
    (α : ι) (i j : I) (hij : i ≠ j) (hα : P.root α = e i - e j) :
    P.coroot' α = e.coord i - e.coord j := by
  apply corootFunctional_eq_of_preserving_reflection P α
  · norm_num [hα, Basis.coord_apply, Finsupp.single_apply, hij, hij.symm]
  · rw [hα, he]
    exact coordinate_difference_reflection_preserves_D e i j hij

theorem typeD_sum_corootFunctional (P : RootPairing ι ℝ V N) [P.IsRootSystem]
    (e : Basis I ℝ V) (he : Set.range P.root = rootSetD e)
    (α : ι) (i j : I) (hij : i ≠ j) (hα : P.root α = e i + e j) :
    P.coroot' α = e.coord i + e.coord j := by
  apply corootFunctional_eq_of_preserving_reflection P α
  · norm_num [hα, Basis.coord_apply, Finsupp.single_apply, hij, hij.symm]
  · rw [hα, he]
    exact coordinate_sum_reflection_preserves_D e i j hij

theorem invariantForm_two_mul_apply_root (P : RootPairing ι ℝ V N)
    (B : P.InvariantForm) (α : ι) (x : V) :
    2 * B.form x (P.root α) = P.coroot' α x * B.form (P.root α) (P.root α) := by
  have he := B.isOrthogonal_reflection α x (P.root α)
  rw [P.reflection_apply, P.reflection_apply_self] at he
  simp only [map_neg, map_sub, map_smul, LinearMap.neg_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul] at he
  linarith

end ClassicalFPP.SectionSix
