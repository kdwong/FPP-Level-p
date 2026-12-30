import AlgebraicFPP.IntegralCartanBasis
import ClassicalFPP.LowestWeightLattice

/-! Existence of lowest types for nonzero rational representations. -/
noncomputable section
open Module LieAlgebra
open scoped TensorProduct
namespace ClassicalFPP.CompactWeightData
open WeightLattice
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  {P : CartanPair A₀ g₀} (D : CompactWeightData P)

/-- The set of highest weights lies in a lattice in the underlying real
vector space of the dual Cartan. -/
theorem highestWeights_in_lattice :
    ∃ (s : Set (Dual ℂ D.h)) (b : Basis s ℝ (Dual ℂ D.h)),
      ∀ (τ : CompactType A₀) (μ : Dual ℂ D.h), D.IsHighestWeight τ μ →
        μ ∈ Submodule.span ℤ (Set.range b) := by
  classical
  obtain ⟨s, b, hb⟩ := exists_integral_basis D
  letI : Finite s := Module.Finite.finite_basis b
  letI := Fintype.ofFinite s
  have hr := (b.dualBasis.linearIndependent.restrict_scalars' ℝ).linearIndepOn_id
  refine ⟨_, Basis.extend hr, ?_⟩
  intro τ μ hμ
  have hsub : Set.range b.dualBasis ⊆ Set.range (Basis.extend hr) := by
    rw [Basis.range_extend]
    exact hr.subset_extend _
  apply Submodule.span_mono hsub
  rw [← b.dualBasis.sum_repr μ]
  apply Submodule.sum_mem
  intro i _
  obtain ⟨z, hz⟩ := hb i τ μ hμ
  rw [b.dualBasis_repr, hz, Int.cast_smul_eq_zsmul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

/-- Every nonzero rational compact representation has a lowest type for
the given positive definite weight form, including when several types
minimize the norm. -/
theorem exists_lowest {V : Type*} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    (ρ : RationalRepresentation A₀ V) : ∃ μ, D.IsLowest ρ μ := by
  obtain ⟨s, b, hb⟩ := D.highestWeights_in_lattice
  letI : FiniteDimensional ℝ (Dual ℂ D.h) := Module.Finite.trans ℂ _
  letI : Finite s := Module.Finite.finite_basis b
  exact exists_lowest_rational_compact_type_of_lattice D ρ b fun τ μ _ hμ ↦ hb τ μ hμ

end ClassicalFPP.CompactWeightData
