import SharedGK.RationalRepresentations.SmoothRestriction
import ClassicalFPP.SectionFourPlaneOriginalSourceMultiplicity
import ClassicalFPP.SectionFourPlaneTargetDifferential

/-! Multiplicity one of the target compact type in the actual induced representation. -/

noncomputable section
open Representation Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance targetMultiplicityReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

private local instance targetMultiplicityTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

local notation "O₂" => planeOriginalPlaneCompact
local notation "Iₒ" => 𝓘(ℝ, planeOriginalPlaneCompactModel)
local notation "Iₖ" => 𝓘(ℝ, planeCompactRealModel)
local notation "I₂" => 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)

section GeneralTarget

variable {V D : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  [LieRingModule compactLie V] [LieModule ℂ compactLie V]
  [LieModule.IsIrreducible ℂ compactLie V]
  [AddCommGroup D] [Module ℂ D] [LieRingModule planeLie D] [LieModule ℂ planeLie D]
  (ρ : Representation ℂ O₂ D) (η : Representation ℂ planeCompactGroup V)
  (h : SmoothCompactCompatibility (IG := I₂) (IK := Iₒ) (O₂).subtype ρ
    ((planeUntwistedAction (D := D)).comp
      (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom))
  (hη : IsSmoothFiniteRepresentation (I := Iₖ) inferInstance η)
  (hH : ∀ z : V, ⁅cartanH, z⁆ = (-2 * Complex.I) •
    finiteRepresentationDifferential inferInstance (η.comp planeOriginalPlaneCompactInclusion)
      (hη.comp planeOriginalPlaneCompactInclusion planeOriginalPlaneCompactInclusion_smooth)
      planeOriginalCircleTangent z)

include h hη hH in
theorem planeOriginalTargetIntertwiner_scalar
    (k : ℕ) (hk : 0 < k) (w : V)
    (P : compact_sl2.HasPrimitiveVectorWith w (2 * ((k : ℂ) + 1))) (vp vm : D)
    (Pp : plane_sl2.symm.HasPrimitiveVectorWith vp (-(k : ℂ)))
    (Pm : plane_sl2.HasPrimitiveVectorWith vm (-(k : ℂ)))
    (hgen : LieSubmodule.lieSpan ℂ planeLie ({vp, vm} : Set D) = ⊤)
    (j : η.IntertwiningMap (planeOriginalSpecialOrthogonalInduction ρ)) (hj : j ≠ 0)
    (F : η.IntertwiningMap (planeOriginalSpecialOrthogonalInduction ρ)) :
    ∃ a : ℂ, F = a • j := by
  let μ : Representation ℂ O₂ V := η.comp planeOriginalPlaneCompactInclusion
  let hμ := hη.comp planeOriginalPlaneCompactInclusion planeOriginalPlaneCompactInclusion_smooth
  let R := planeOriginalFibreRestriction ρ η
  have hjR : R j ≠ 0 := by
    intro hz
    apply hj
    apply planeOriginalFibreRestriction_injective ρ η
    simpa only [map_zero] using hz
  have hh (d : D) : ⁅planeH, d⁆ = -Complex.I •
      smoothLocallyFiniteDifferential h.isSmoothLocallyFinite planeOriginalCircleTangent d :=
    planeOriginalInducing_cartan ρ h d
  obtain ⟨a, ha⟩ := plane_compactIntertwiner_scalar μ ρ hμ h.isSmoothLocallyFinite
    planeOriginalCircleTangent hH hh planeOriginalPlaneReflection
    planeOriginalPlaneReflection_adjoint k hk w P vp vm Pp Pm hgen (R j) hjR (R F)
  refine ⟨a, planeOriginalFibreRestriction_injective ρ η ?_⟩
  change R F = R (a • j)
  rw [map_smul]
  exact ha

include h hη hH in
theorem planeOriginalTargetMultiplicity_one
    (k : ℕ) (hk : 0 < k) (w : V)
    (P : compact_sl2.HasPrimitiveVectorWith w (2 * ((k : ℂ) + 1))) (vp vm : D)
    (Pp : plane_sl2.symm.HasPrimitiveVectorWith vp (-(k : ℂ)))
    (Pm : plane_sl2.HasPrimitiveVectorWith vm (-(k : ℂ)))
    (hgen : LieSubmodule.lieSpan ℂ planeLie ({vp, vm} : Set D) = ⊤)
    (j : η.IntertwiningMap (planeOriginalSpecialOrthogonalInduction ρ)) (hj : j ≠ 0) :
    Module.finrank ℂ (η.IntertwiningMap (planeOriginalSpecialOrthogonalInduction ρ)) = 1 := by
  have hs : Submodule.span ℂ {j} = ⊤ := by
    apply top_unique
    intro F _
    obtain ⟨a, rfl⟩ := planeOriginalTargetIntertwiner_scalar ρ η h hη hH
      k hk w P vp vm Pp Pm hgen j hj F
    exact (Submodule.span ℂ {j}).smul_mem a (Submodule.mem_span_singleton_self j)
  have hd : Module.finrank ℂ (Submodule.span ℂ {j}) = 1 := finrank_span_singleton hj
  have ht : Module.finrank ℂ
      (⊤ : Submodule ℂ (η.IntertwiningMap (planeOriginalSpecialOrthogonalInduction ρ))) = 1 := by
    rw [← hs]
    exact hd
  simpa only [finrank_top] using ht

end GeneralTarget

section ConstructedTarget

variable {U D : Type*} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
  [LieRingModule compactLie U] [LieModule ℂ compactLie U]
  [AddCommGroup D] [Module ℂ D] [LieRingModule planeLie D] [LieModule ℂ planeLie D]
  (ρ : Representation ℂ O₂ D)
  (h : SmoothCompactCompatibility (IG := I₂) (IK := Iₒ) (O₂).subtype ρ
    ((planeUntwistedAction (D := D)).comp
      (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom))
  (τ : Representation ℂ planeCompactGroup U)
  (hτ : IsSmoothFiniteRepresentation (I := Iₖ) inferInstance τ)
  (hτd : ∀ (X : GroupLieAlgebra Iₖ planeCompactGroup) (u : U),
    finiteRepresentationDifferential inferInstance τ hτ X u =
      ⁅planeCompactLieEquiv (1 ⊗ₜ[ℝ] X), u⁆)

include h in
/-- Every nonzero occurrence of the constructed target compact type has multiplicity one. -/
theorem planeTargetRepresentation_multiplicity_one
    (k : ℕ) (hk : 0 < k) (v : U)
    (P : compact_sl2.HasPrimitiveVectorWith v (2 * (k : ℂ)))
    (φ : U →ₗ[ℂ] D) (hv : φ v ≠ 0) (vp vm : D)
    (Pp : plane_sl2.symm.HasPrimitiveVectorWith vp (-(k : ℂ)))
    (Pm : plane_sl2.HasPrimitiveVectorWith vm (-(k : ℂ)))
    (hgen : LieSubmodule.lieSpan ℂ planeLie ({vp, vm} : Set D) = ⊤)
    (j : (planeTargetRepresentation τ hτ hτd k v).IntertwiningMap
      (planeOriginalSpecialOrthogonalInduction ρ)) (hj : j ≠ 0) :
    Module.finrank ℂ ((planeTargetRepresentation τ hτ hτd k v).IntertwiningMap
      (planeOriginalSpecialOrthogonalInduction ρ)) = 1 := by
  letI := planeTargetSubmodule_finite τ hτ k v
  letI : LieModule.IsIrreducible ℂ compactLie (targetSubmodule (k : ℂ) v) :=
    targetSubmodule_irreducible φ k (Nat.ne_of_gt hk) v P hv
  let w : targetSubmodule (k : ℂ) v :=
    ⟨targetHighest (k : ℂ) v, LieSubmodule.subset_lieSpan (Set.mem_singleton _)⟩
  have Pa := targetHighest_primitive φ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)) v P hv
  have Pw : compact_sl2.HasPrimitiveVectorWith w (2 * ((k : ℂ) + 1)) := by
    refine ⟨?_, Subtype.ext Pa.lie_h, Subtype.ext Pa.lie_e⟩
    intro hw
    exact Pa.ne_zero (congrArg Subtype.val hw)
  refine planeOriginalTargetMultiplicity_one (V := targetSubmodule (k : ℂ) v) ρ
    (planeTargetRepresentation τ hτ hτd k v) h
    (planeTargetRepresentation_smooth τ hτ hτd k v) ?_
    k hk w Pw vp vm Pp Pm hgen j hj
  exact planeTargetRepresentation_circle_cartan τ hτ hτd k v

end ConstructedTarget

end ClassicalFPP.SectionFour.RealPlane
