import ClassicalFPP.SpinHighestWeights
import ClassicalFPP.SpinWeightNorm
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBGenuinePlanePeriod

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxErrors 12
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CliffordAlgebra Module Representation RealCoveringGroup
open Langlands.RealCoveringGroups Langlands.ClassicalAndExceptionalGroups
open scoped ContDiff Manifold TensorProduct BigOperators Matrix.Norms.Operator

namespace ClassicalFPP.SpinClifford

attribute [local instance] LieRing.ofAssociativeRing
  canonicalComplexRealModule canonicalComplexScalarTower

variable {n : ℕ} {L V : Type*} [Group L] [TopologicalSpace L]
  [IsTopologicalGroup L] [T2Space L]
  [TopologicalSpace (CliffordAlgebra (realForm (Fin (n + 1))))]
  [IsModuleTopology ℝ (CliffordAlgebra (realForm (Fin (n + 1))))]
  (C : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) L)
  (hp : IsCoveringMap (C.proj : L → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))

local notation "𝔰𝔬" => ↥(LieAlgebra.Orthogonal.so (Fin (n + 1)) ℝ).toSubmodule
local notation "Iₖ" => 𝓘(ℝ, 𝔰𝔬)
local notation "Planes" => (Fin 2 ⊕ Fin (Fintype.card (Fin (n + 1)) - 2)) ≃ Fin (n + 1)

variable [AddCommGroup V] [Module ℂ V]
  (hV : Module.Finite ℂ V) (ρ : Representation ℂ L V)

/-- The existing smoothness predicate for the canonical covering charts. -/
abbrev IsCompactSpinSmooth : Prop :=
  letI := typeACoveredCompactChartedSpace C hp;
  IsSmoothFiniteRepresentation (I := Iₖ) hV ρ

/-- The imaginary differential of an actual oriented coordinate-plane rotation. -/
def compactPlaneWeightOperator
    (hρ : IsCompactSpinSmooth C hp hV ρ) (u : Planes) : Module.End ℂ V :=
  letI := typeACoveredCompactChartedSpace C hp;
  letI := typeACoveredCompactLieGroup C hp;
  imaginaryFiniteRepresentationDifferential hV ρ hρ
    (rootCompactGenerator (I := Iₖ) (typeACoveredCompactPlaneRotation C hp u)
      (typeACoveredCompactPlaneRotation_zero C hp u))

/-- The existing highest-weight predicate in the canonical covering charts. -/
abbrev HasCompactSpinHighestWeight
    (hρ : IsCompactSpinSmooth C hp hV ρ)
    (Ξ : TypeBRightCompactRowCoordinates C hp)
    (weight : Fin ((n + 1) / 2) → ℂ) : Prop :=
  letI := typeACoveredCompactChartedSpace C hp;
  letI := typeACoveredCompactLieGroup C hp;
  HasPairedCompactHighestWeight Ξ.p Ξ.opp Ξ.ho Ξ.h Ξ.d hV ρ hρ weight

variable (hρ : IsCompactSpinSmooth C hp hV ρ)

include hp hV hρ

variable (E : L ≃ₜ* compactSpin (Fin (n + 1)))
  (hz : (E C.z : CliffordAlgebra (realForm (Fin (n + 1)))) = -1)
  (hx : ∀ g, (C.proj g).val = LinearMap.toMatrixAlgEquiv'
    (spinVectorAction (realForm (Fin (n + 1))) (E g) : Module.End ℝ (Fin (n + 1) → ℝ)))
  (hg : C.IsGenuine ρ)

include hz hx hg

/-- Every actual plane weight in every genuine finite-dimensional compact Spin representation is an odd half-integer. -/
theorem genuine_compact_plane_weight (u : Planes) (z : ℂ)
    (hz' : (compactPlaneWeightOperator C hp hV ρ hρ u).HasEigenvalue z) :
    ∃ m : ℤ, Odd m ∧ z = (m : ℂ) / 2 := by
  letI := typeACoveredCompactChartedSpace C hp
  letI := typeACoveredCompactLieGroup C hp
  exact genuine_four_pi_period_imaginary_eigenvalue hV ρ hρ
    (typeACoveredCompactPlaneRotation C hp u)
    (contMDiff_typeACoveredCompactPlaneRotation C hp u)
    (typeACoveredCompactPlaneRotation_zero C hp u)
    (typeACoveredCompactPlaneRotation_add C hp u)
    (typeACoveredCompactPlaneRotation_four_pi C hp u)
    (genuine_typeBCoveredCompactPlaneRotation_two_pi C hp E hz hx ρ hg u) z hz'

theorem genuine_compact_plane_weight_norm (u : Planes) (z : ℂ)
    (hz' : (compactPlaneWeightOperator C hp hV ρ hρ u).HasEigenvalue z) :
    (1 / 2 : ℝ) ≤ ‖z‖ := by
  letI := typeACoveredCompactChartedSpace C hp
  letI := typeACoveredCompactLieGroup C hp
  obtain ⟨m, hm, rfl⟩ := genuine_compact_plane_weight C hp hV ρ hρ E hz hx hg u z hz'
  have h := odd_int_half_abs_ge m hm
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  simpa only [norm_div, Complex.norm_intCast, Complex.norm_ofNat] using h

/-- The actual paired highest-weight coordinates lie in the genuine half-integral lattice. -/
theorem genuine_paired_highestWeight_lattice (Ξ : TypeBRightCompactRowCoordinates C hp)
    (weight : Fin ((n + 1) / 2) → ℂ)
    (H : HasCompactSpinHighestWeight C hp hV ρ hρ Ξ weight)
    (i : Fin ((n + 1) / 2)) :
    ∃ m : ℤ, Odd m ∧ weight i = (m : ℂ) / 2 := by
  letI := typeACoveredCompactChartedSpace C hp
  letI := typeACoveredCompactLieGroup C hp
  obtain ⟨v, hv, hw, _⟩ := H
  apply genuine_compact_plane_weight C hp hV ρ hρ E hz hx hg (Ξ.e i) (weight i)
  apply Module.End.hasEigenvalue_of_hasEigenvector
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv⟩
  change complexifiedFiniteRepresentationDifferential hV ρ hρ
    (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₖ)
      (typeACoveredCompactPlaneRotation C hp (Ξ.e i))
      (typeACoveredCompactPlaneRotation_zero C hp (Ξ.e i))) v = weight i • v
  rw [← Ξ.d.symm_apply_apply (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₖ)
    (typeACoveredCompactPlaneRotation C hp (Ξ.e i))
    (typeACoveredCompactPlaneRotation_zero C hp (Ξ.e i))), Ξ.hd]
  exact hw i

theorem genuine_paired_highestWeight_abs_re (Ξ : TypeBRightCompactRowCoordinates C hp)
    (weight : Fin ((n + 1) / 2) → ℂ)
    (H : HasCompactSpinHighestWeight C hp hV ρ hρ Ξ weight)
    (i : Fin ((n + 1) / 2)) :
    (weight i).im = 0 ∧ (1 / 2 : ℝ) ≤ |(weight i).re| := by
  letI := typeACoveredCompactChartedSpace C hp
  letI := typeACoveredCompactLieGroup C hp
  obtain ⟨m, hm, he⟩ := genuine_paired_highestWeight_lattice C hp hV ρ hρ E hz hx hg Ξ weight H i
  rw [he]
  constructor
  · simp
  · simpa using odd_int_half_abs_ge m hm

theorem genuine_typeD_highestWeight_norm_minimum (Ξ : TypeBRightCompactRowCoordinates C hp)
    (weight : Fin ((n + 1) / 2) → ℂ)
    (H : HasCompactSpinHighestWeight C hp hV ρ hρ Ξ weight)
    (hdom : ∀ i j, i < j → (weight j).re ≤ (weight i).re ∧ -(weight j).re ≤ (weight i).re) :
    ∑ i : Fin ((n + 1) / 2), (1 / 2 + twiceCompactRho false i) ^ 2 ≤
      ∑ i : Fin ((n + 1) / 2), ((weight i).re + twiceCompactRho false i) ^ 2 :=
  typeD_shifted_norm_minimum _
    (fun i ↦ (genuine_paired_highestWeight_abs_re C hp hV ρ hρ E hz hx hg Ξ weight H i).2) hdom

theorem genuine_typeB_highestWeight_norm_minimum (Ξ : TypeBRightCompactRowCoordinates C hp)
    (weight : Fin ((n + 1) / 2) → ℂ)
    (H : HasCompactSpinHighestWeight C hp hV ρ hρ Ξ weight)
    (hdom : ∀ i, 0 ≤ (weight i).re) :
    ∑ i : Fin ((n + 1) / 2), (1 / 2 + twiceCompactRho true i) ^ 2 ≤
      ∑ i : Fin ((n + 1) / 2), ((weight i).re + twiceCompactRho true i) ^ 2 :=
  typeB_shifted_norm_minimum _
    (fun i ↦ (genuine_paired_highestWeight_abs_re C hp hV ρ hρ E hz hx hg Ξ weight H i).2) hdom

end ClassicalFPP.SpinClifford
