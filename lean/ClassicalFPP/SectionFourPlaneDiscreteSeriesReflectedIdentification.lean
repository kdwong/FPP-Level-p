import SharedGK.RationalRepresentations.SmoothRestriction
import ClassicalFPP.SectionFourPlaneDiscreteSeriesAbstractIdentification

/-! The two primitive strings are related by the actual orthogonal-plane
reflection. -/

noncomputable section

open Matrix Representation Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped Matrix TensorProduct Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing
set_option linter.style.haveILetI false

local notation "Iₒ" => 𝓘(ℝ, planeOriginalPlaneCompactModel)
local notation "I₂" => 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)

theorem planeReflectedPrimitiveData
    {D : Type*} [AddCommGroup D] [Module ℂ D]
    [LieRingModule planeLie D] [LieModule ℂ planeLie D]
    (ρ : Representation ℂ planeOriginalPlaneCompact D)
    (h : SmoothCompactCompatibility (IG := I₂) (IK := Iₒ)
      planeOriginalPlaneCompact.subtype ρ
      ((planeUntwistedAction (D := D)).comp
        (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom))
    [IsSimpleModule (jointActionAlgebra ρ
      ((planeUntwistedAction (D := D)).comp
        (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom)) D]
    (k : ℕ) (hk : 2 ≤ k)
    (hlow : HasLowestPlaneCircleWeight (D := D) k)
    (vp : D) (hvp0 : vp ≠ 0)
    (hvpH : ⁅planeH, vp⁆ = (k : ℂ) • vp) :
    let vm := ρ planeOriginalPlaneReflection vp
    ⁅planeF, vp⁆ = 0 ∧ vm ≠ 0 ∧
      ⁅planeH, vm⁆ = -(k : ℂ) • vm ∧
      ⁅planeE, vm⁆ = 0 ∧
      LieSubmodule.lieSpan ℂ planeLie ({vp, vm} : Set D) = ⊤ := by
  let vm := ρ planeOriginalPlaneReflection vp
  have hHf : ⁅planeH, ⁅planeF, vp⁆⁆ =
      ((k : ℂ) - 2) • ⁅planeF, vp⁆ := by
    rw [leibniz_lie, plane_sl2.lie_lie_smul_f ℂ,
      neg_lie, smul_lie, hvpH, lie_smul]
    module
  have hFp : ⁅planeF, vp⁆ = 0 :=
    hlow.2 ((k : ℤ) - 2) (by omega) (by omega) _ (by simpa using hHf)
  have hvm0 : vm ≠ 0 := by
    intro hz
    apply hvp0
    have he := congrArg (ρ planeOriginalPlaneReflection) hz
    simpa only [vm, ← Module.End.mul_apply, ← map_mul,
      planeOriginalPlaneReflection_square, map_one,
      Module.End.one_apply, map_zero] using he
  have hvmH : ⁅planeH, vm⁆ = -(k : ℂ) • vm := by
    have he := planeOriginalInducing_reflection_cartan ρ h vp
    rw [hvpH, map_smul] at he
    apply neg_injective
    simpa only [vm, neg_smul, neg_neg] using he.symm
  have hHe : ⁅planeH, ⁅planeE, vm⁆⁆ =
      (-(k : ℂ) + 2) • ⁅planeE, vm⁆ := by
    rw [leibniz_lie, plane_sl2.lie_h_e_smul ℂ,
      smul_lie, hvmH, lie_smul]
    module
  have hvmE : ⁅planeE, vm⁆ = 0 :=
    hlow.2 (-(k : ℤ) + 2) (by omega) (by omega) _ (by simpa using hHe)
  exact ⟨hFp, hvm0, hvmH, hvmE,
    planeOriginalReflectedPair_lieSpan_eq_top ρ h vp hvp0⟩

/-- The original compact reflection carries every vector in the positive
weight string to the corresponding vector in the negative string. -/
theorem planeOriginalReflection_positiveString
    {D : Type*} [AddCommGroup D] [Module ℂ D]
    [LieRingModule planeLie D] [LieModule ℂ planeLie D]
    (ρ : Representation ℂ planeOriginalPlaneCompact D)
    (h : SmoothCompactCompatibility (IG := I₂) (IK := Iₒ)
      planeOriginalPlaneCompact.subtype ρ
      ((planeUntwistedAction (D := D)).comp
        (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom))
    (vp : D) (n : ℕ) :
    ρ planeOriginalPlaneReflection (planePositiveString vp n) =
      planeNegativeString (ρ planeOriginalPlaneReflection vp) n := by
  induction n with
  | zero => simp [planePositiveString, planeNegativeString]
  | succ n ih =>
      rw [planePositiveString,
        (planeOriginalInducing_reflection_root ρ h _).1, ih]
      simp [planeNegativeString, pow_succ', Module.End.mul_apply]

/-- Reflection carries the negative string back to the positive string. -/
theorem planeOriginalReflection_negativeString
    {D : Type*} [AddCommGroup D] [Module ℂ D]
    [LieRingModule planeLie D] [LieModule ℂ planeLie D]
    (ρ : Representation ℂ planeOriginalPlaneCompact D)
    (h : SmoothCompactCompatibility (IG := I₂) (IK := Iₒ)
      planeOriginalPlaneCompact.subtype ρ
      ((planeUntwistedAction (D := D)).comp
        (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom))
    (vp : D) (n : ℕ) :
    ρ planeOriginalPlaneReflection
        (planeNegativeString (ρ planeOriginalPlaneReflection vp) n) =
      planePositiveString vp n := by
  have he := congrArg (ρ planeOriginalPlaneReflection)
    (planeOriginalReflection_positiveString ρ h vp n)
  simpa only [← Module.End.mul_apply, ← map_mul,
    planeOriginalPlaneReflection_square, map_one, Module.End.one_apply]
    using he.symm

/-- The canonical map from the two-string module respects the actual
orthogonal-plane reflection. -/
theorem planeAbstractStringMap_reflection
    {D : Type*} [AddCommGroup D] [Module ℂ D]
    [LieRingModule planeLie D] [LieModule ℂ planeLie D]
    (ρ : Representation ℂ planeOriginalPlaneCompact D)
    (h : SmoothCompactCompatibility (IG := I₂) (IK := Iₒ)
      planeOriginalPlaneCompact.subtype ρ
      ((planeUntwistedAction (D := D)).comp
        (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom))
    (k : ℕ) (hk : 0 < k) (vp : D) :
    let vm := ρ planeOriginalPlaneReflection vp
    (planeAbstractStringMap vp vm).comp
        (planeDiscreteCompactAction k hk planeOriginalPlaneReflection) =
      (ρ planeOriginalPlaneReflection).comp
        (planeAbstractStringMap vp vm) := by
  dsimp only
  apply Finsupp.lhom_ext
  rintro ⟨s, n⟩ c
  change (planeAbstractStringMap vp (ρ planeOriginalPlaneReflection vp))
      ((planeDiscreteCompactAction k hk planeOriginalPlaneReflection)
        (Finsupp.single (s, n) c)) =
    ρ planeOriginalPlaneReflection
      (planeAbstractStringMap vp (ρ planeOriginalPlaneReflection vp)
        (Finsupp.single (s, n) c))
  rw [← Finsupp.smul_single_one (s, n) c]
  simp only [map_smul]
  congr 1
  change (planeAbstractStringMap vp (ρ planeOriginalPlaneReflection vp))
      ((planeDiscreteCompactAction k hk planeOriginalPlaneReflection)
        (planeDiscreteBasis s n)) =
    ρ planeOriginalPlaneReflection
      (planeAbstractStringMap vp (ρ planeOriginalPlaneReflection vp)
        (planeDiscreteBasis s n))
  cases s with
  | false =>
      rw [planeDiscreteCompactAction_reflection_negative,
        planeAbstractStringMap_basis, planeAbstractStringMap_basis]
      exact (planeOriginalReflection_negativeString ρ h vp n).symm
  | true =>
      rw [planeDiscreteCompactAction_reflection_positive,
        planeAbstractStringMap_basis, planeAbstractStringMap_basis]
      exact (planeOriginalReflection_positiveString ρ h vp n).symm

end ClassicalFPP.SectionFour.RealPlane
