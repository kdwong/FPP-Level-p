import ClassicalFPP.RationalLowestExistence
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.InnerProductSpace.Basic

noncomputable section

open Module

namespace ClassicalFPP

/-- A shifted positive definite quadratic form has finite sublevels on an integral basis lattice. -/
theorem finite_positiveForm_lattice_sublevels {E ι : Type*}
    [AddCommGroup E] [Module ℝ E] [Finite ι] (b : Basis ι ℝ E)
    (B : LinearMap.BilinForm ℝ E) (hB : B.IsSymm)
    (hpos : ∀ v, v ≠ 0 → 0 < B v v) (a : E) (r : ℝ) :
    {v : E | v ∈ Submodule.span ℤ (Set.range b) ∧ B (v + a) (v + a) ≤ r}.Finite := by
  let c : InnerProductSpace.Core ℝ E :=
    { inner := fun x y ↦ B x y
      conj_inner_symm := fun x y ↦ by change B y x = B x y; exact hB.eq y x
      re_inner_nonneg := fun x ↦ by
        change 0 ≤ B x x
        by_cases hx : x = 0
        · simp [hx]
        · exact (hpos x hx).le
      add_left := fun x y z ↦ by simp only [map_add, LinearMap.add_apply]
      smul_left := fun x y t ↦ by
        change B (t • x) y = t * B x y
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      definite := fun x hx ↦ by
        by_contra hn
        exact (ne_of_gt (hpos x hn)) hx }
  let : InnerProductSpace.Core ℝ E := c
  let : NormedAddCommGroup E := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let : NormedSpace ℝ E := InnerProductSpace.Core.toNormedSpace (𝕜 := ℝ)
  let : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  refine (ZSpan.setFinite_inter b (Metric.isBounded_closedBall
    (x := -a) (r := Real.sqrt r))).subset ?_
  rintro v ⟨hv, hr⟩
  refine ⟨?_, hv⟩
  rw [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add]
  change Real.sqrt (B (v + a) (v + a)) ≤ Real.sqrt r
  exact Real.sqrt_le_sqrt hr

variable {A₀ g₀ V : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀]
  [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [AddCommGroup V] [Module ℂ V] [Nontrivial V]
  {P : CartanPair A₀ g₀} (D : CompactWeightData P) (ρ : RationalRepresentation A₀ V)

/-- Highest weights in an integral basis lattice have a lowest occurring compact type. -/
theorem exists_lowest_rational_compact_type_of_lattice {ι : Type*} [Finite ι]
    (b : Basis ι ℝ (Module.Dual ℂ D.h))
    (hweights : ∀ τ μ, τ.Occurs ρ → D.IsHighestWeight τ μ →
      μ ∈ Submodule.span ℤ (Set.range b)) :
    ∃ τ, D.IsLowest ρ τ := by
  apply exists_lowest_rational_compact_type D ρ
  intro r
  refine ((finite_positiveForm_lattice_sublevels b D.weightForm D.symmetric D.positive
    (2 • D.rho) r).image D.cost).subset ?_
  rintro a ⟨⟨⟨τ, μ⟩, ⟨hτ, hμ⟩, rfl⟩, hr⟩
  exact ⟨μ, ⟨hweights τ μ hτ hμ, hr⟩, rfl⟩

end ClassicalFPP
