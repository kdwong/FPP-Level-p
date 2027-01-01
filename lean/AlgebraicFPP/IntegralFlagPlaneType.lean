import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagPlaneDegree
import ClassicalFPP.SectionFourPlaneTargetDifferential
import ClassicalFPP.SectionFourPlaneVkTransition

/-! Identification of the raised type by its compact dimension. -/
noncomputable section
open Representation Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1280000
set_option maxRecDepth 3000
set_option Elab.async false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane
attribute [local instance 100] LieRing.ofAssociativeRing

private local instance degreeReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance degreeTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

local notation "Iₒ" => 𝓘(ℝ, planeOriginalPlaneCompactModel)
local notation "I₂" => 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
local notation "Iₖ" => 𝓘(ℝ, planeCompactRealModel)

variable {U : Type*} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
  (τ : Representation ℂ planeCompactGroup U)
  (hτ : IsSmoothFiniteRepresentation (I := Iₖ) inferInstance τ)
  [Representation.IsIrreducible τ]

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
  [LieRingModule compactLie W] [LieModule ℂ compactLie W]
  (σ : Representation ℂ planeCompactGroup W)
  (hσ : IsSmoothFiniteRepresentation (I := Iₖ) inferInstance σ)
  (hs : ∀ (X : GroupLieAlgebra Iₖ planeCompactGroup) (w : W),
    finiteRepresentationDifferential inferInstance σ hσ X w =
      ⁅planeCompactLieEquiv (1 ⊗ₜ[ℝ] X),w⁆)

include hτ in
theorem planeTarget_equiv (k : ℕ) (hk : k ≠ 0) (v : W)
    (P : compact_sl2.HasPrimitiveVectorWith v (2 * (k : ℂ)))
    (hd : Module.finrank ℂ U = 2 * (k+1) + 1) :
    ∃ f : U ≃ₗ[ℂ] (targetSubmodule (k : ℂ) v),
      ∀ g x, f (τ g x) = planeTargetRepresentation σ hσ hs k v g (f x) := by
  letI : LieRingModule compactLie U := LieRingModule.compLieHom U (planeCompactDifferential τ hτ)
  letI : LieModule ℂ compactLie U := LieModule.compLieHom U (planeCompactDifferential τ hτ)
  letI : LieModule.IsIrreducible ℂ compactLie U := planeCompactDifferential_irreducible τ hτ
  let T := targetSubmodule (k : ℂ) v
  let _ : Module.Finite ℂ T := planeTargetSubmodule_finite σ hσ k v
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one ℂ P.ne_zero
  have hv : φ v ≠ 0 := hφ.symm ▸ one_ne_zero
  letI : LieModule.IsIrreducible ℂ compactLie (targetSubmodule (k : ℂ) v) :=
    targetSubmodule_irreducible φ k hk v P hv
  let w : targetSubmodule (k : ℂ) v :=
    ⟨targetHighest (k : ℂ) v, LieSubmodule.subset_lieSpan (Set.mem_singleton _)⟩
  have Pa := targetHighest_primitive φ (Nat.cast_ne_zero.mpr hk) v P hv
  have Pw : compact_sl2.HasPrimitiveVectorWith w (2 * ((k : ℂ) + 1)) := by
    refine ⟨?_,Subtype.ext Pa.lie_h,Subtype.ext Pa.lie_e⟩
    intro hw
    exact Pa.ne_zero (congrArg Subtype.val hw)
  obtain ⟨u,Pu⟩ := planeCompact_existsPrimitive_of_finrank τ hτ _ hd
  let _ : IsNoetherian ℂ T := isNoetherian_of_isNoetherianRing_of_finite ℂ T
  obtain ⟨F⟩ := TauCeti.nonempty_lieModuleEquiv_of_hasPrimitiveVectorWith
    (n := 2 * (k+1)) compact_sl2_spans
    (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using Pu)
    (by simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one] using Pw)
  let f := F.toLinearEquiv
  letI : ConnectedSpace planeCompactGroup :=
    (pathConnectedSpace_standardSpecialOrthogonal (J := Fin 3)).connectedSpace
  refine ⟨f,isIntertwining_of_finiteRepresentationDifferential inferInstance
    (planeTargetSubmodule_finite σ hσ k v) τ _ hτ
    (planeTargetRepresentation_smooth σ hσ hs k v) f.toLinearMap ?_⟩
  intro X x
  rw [planeCompactDifferential_real τ hτ,planeTargetRepresentation_differential σ hσ hs]
  exact F.map_lie (planeCompactLieEquiv ((1 : ℂ) ⊗ₜ[ℝ] X)) x

#print axioms planeTarget_equiv
end ClassicalFPP.SectionFour.RealPlane
