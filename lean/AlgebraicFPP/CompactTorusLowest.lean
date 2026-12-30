import AlgebraicFPP.HCForms
import AlgebraicFPP.CompactTorusLattice
import ClassicalFPP.LowestWeightLattice

/-! Existence of a lowest compact type for both orthogonal lattices.
No normalization of the positive definite form is required. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Module ClassicalFPP.RationalComodule ClassicalFPP.SectionSeven
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxRecDepth 2800
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

variable {I A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation] {D : CompactWeightData P} {B : Basis I ℂ D.h}

variable [Fintype I] [DecidableEq I] {d : ℂ} (R : CompactTorusMap D B d)
  {V : Type} [AddCommGroup V] [Module ℂ V]

include R in
/-- Every nonzero rational action has a lowest type if the compact
Cartan is spanned by the differentials of a covering torus. -/
theorem CompactTorusMap.exists_lowest (hd : d ≠ 0)
    [Nontrivial V] (ρ : RationalRepresentation A₀ V) : ∃ μ, D.IsLowest ρ μ := by
  let u : ℂˣ := Units.mk0 d hd
  have h : LinearIndependent ℂ (fun i ↦ d⁻¹ • B.dualBasis i) :=
    B.dualBasis.linearIndependent.units_smul (fun _ ↦ u⁻¹)
  have hr := (h.restrict_scalars' ℝ).linearIndepOn_id
  let b := Basis.extend hr
  have : FiniteDimensional ℝ (Dual ℂ D.h) := Module.Finite.trans ℂ _
  have := Module.Finite.finite_basis b
  apply exists_lowest_rational_compact_type_of_lattice D ρ b
  intro τ χ _ hχ
  refine Submodule.span_mono ?_ (R.in_lattice hd hχ)
  rw [show b = Basis.extend hr from rfl, Basis.range_extend]
  exact hr.subset_extend _

theorem SectionSeven.SpinTorus.exists_lowest (T : SpinTorus D B)
    {X : HC.{0} ρP.pair} (hX : (ABPTV.inCoordinates ρP X).IsIrreducible) : ∃ μ, D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ := by
  let : Nontrivial X.obj.V := hX.1
  exact T.toTorusMap.exists_lowest two_ne_zero (ABPTV.inCoordinates ρP X).coaction

end ClassicalFPP
