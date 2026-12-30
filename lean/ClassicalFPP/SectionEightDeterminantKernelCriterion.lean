import ClassicalFPP.SectionEightHalfDeterminant

/-! The precise dependence of the three determinant lines on the covering group. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open RationalComodule Representations CompactWeightData WithConv
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P}
  {n : ℕ} [P.pairCoordinates.Presentation]
namespace StarCoordinates
variable (C : StarCoordinates D n) (p : DefiningProjection P C.phi)
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
  (hK : ∀ z : ℂ ⊗[ℝ] A, z*z = z → z = 0 ∨ z = 1)
  (hD : D.HasKillingNorm)
local notation "A₁" => ℂ ⊗[ℝ] A
local notation "Λ" => Module.Dual ℂ D.h

include p in
/-- A faithful defining representation gives unscaled diagonal
cocharacters. Thus every compact highest weight is integral. -/
theorem integral_of_faithful (hn : 2 ≤ n)
    (hf : ∀ k, pointRepresentation p.action k = 1 → k = 1)
    {μ : CompactType A} {χ : Λ} (hμ : D.IsHighestWeight μ χ) :
    ∃ m : Fin n → ℤ, ∀ i, χ (C.axes i) = (m i : ℂ) := by
  letI := p.action
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  let T : Fin n → AlgebraicGroupLieAlgebra ℂ (A₁) := fun i ↦ P.compactTangentEquiv (C.axes i)
  obtain ⟨f,hf'⟩ := WeightLattice.torus_of_matrix_cover T (Pi.basisFun ℂ (Fin n))
    (C.projection_differential_injective p) (C.defining_diagonal p) 1
    (fun k h ↦ by rw [pow_one,hf k h])
  let R : CompactTorusMap D C.axes 1 := ⟨f,fun i ↦ by simpa only [Nat.cast_one] using hf' i⟩
  simpa only [one_mul] using R.integral hμ

private theorem square_zpow {G : Type} [Group G] (a : G) (t : ℤ) :
    (a ^ t) ^ (2 : ℕ) = (a ^ (2 : ℕ)) ^ t := by
  rw [← zpow_natCast,← zpow_natCast,← zpow_mul,← zpow_mul,mul_comm]

include hA hK hD in
/-- For the three possible determinant exponents the integral
line occurs on either group, and the two half-integral lines
occur precisely when the projection kernel is nontrivial. -/
theorem determinant_type_iff_kernel (hn : 2 ≤ n)
    (hred : IsLinearlyReductive.{0} (A₁))
    {t : ℤ} (ht : -1 ≤ t ∧ t ≤ 1) :
    (∃ μ : CompactType A, D.IsHighestWeight μ (C.weight (fun _ ↦ t))) ↔
      t = 0 ∨ ∃ k, pointRepresentation p.action k = 1 ∧ k ≠ 1 := by
  constructor
  · rintro ⟨μ,hμ⟩
    by_cases hk : ∃ k, pointRepresentation p.action k = 1 ∧ k ≠ 1
    · exact Or.inr hk
    have hf : ∀ k, pointRepresentation p.action k = 1 → k = 1 :=
      fun k h ↦ Classical.byContradiction fun h' ↦ hk ⟨k,h,h'⟩
    obtain ⟨m,hm⟩ := C.integral_of_faithful p hn hf hμ
    let i : Fin n := ⟨0,by omega⟩
    have he := hm i
    rw [C.weight_axes,div_eq_iff (by norm_num : (2:ℂ) ≠ 0)] at he
    have he' : t = m i * 2 := by exact_mod_cast he
    exact Or.inl (by omega)
  intro h
  apply (C.determinant_type_exists_iff p hA hK hn ht).mpr
  rcases h with rfl|⟨k,hk,hne⟩
  · exact ⟨1,by rw [zpow_zero]; exact one_pow (M := GroupLike ℂ (A₁)) 2⟩
  obtain ⟨η,hη⟩ := C.half_determinant_of_kernel p hA hK hD hn hred k hk hne
  exact ⟨η ^ t,by rw [← hη]; exact square_zpow η t⟩

end StarCoordinates

end ClassicalFPP.SectionEight
