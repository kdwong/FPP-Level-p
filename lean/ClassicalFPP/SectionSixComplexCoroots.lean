import ClassicalFPP.PairedRowCoroots
import ClassicalFPP.SectionSixComplexReflections

/-! Actual complex coroot functionals determined by the orthogonal full-root set. -/

noncomputable section
open Module Langlands.RootData
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

variable {ι I V N : Type*} [Finite ι] [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup N] [Module ℂ N]

theorem complex_orthogonal_short_corootFunctional (P : RootPairing ι ℂ V N) [P.IsRootSystem]
    (E : Type*) (e : Basis I ℂ V) (he : Set.range P.root = compactRowCoordinateRoots E e)
    (α : ι) (i : I) (hα : P.root α = e i) : P.coroot' α = 2 • e.coord i := by
  apply complex_corootFunctional_eq_of_preserving_reflection P α
  · simp [hα, Basis.coord_apply, Finsupp.single_apply]
  · rw [hα, he]
    exact complex_coordinate_short_reflection_preserves E e i

end ClassicalFPP.SectionSix
