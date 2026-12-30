import ClassicalFPP.OrdinaryGradingPairs
import ClassicalFPP.OrdinaryGradedDecomposition

/-! Equivariance of the zero degree projection for all components of the stabilizer. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
namespace ClassicalFPP.OrdinaryGrading
open RationalComodule TauCeti.Comodule
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] (P : CartanPair A g)
  (u : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B)
local notation "G" => ℂ ⊗[ℝ] g
local notation "C" => ℂ ⊗[ℝ] A


variable (H : ℂ ⊗[ℝ] g) (hB : AlgebraicPointsSeparate B)
  (hH : (compactPair P u).adjoint.coact H = H ⊗ₜ[ℂ] (1 : B))
local notation "O" => compactPair P u
local notation "q" => nonnegativeAdjointSubalgebra H
local notation "Z" => OrdinaryInduction.SRV.elementCentralizer H
local notation "Q" => parabolicPair P u H hB hH
local notation "M" => leviPair P u H hB hH

variable (hA : (⨆ z : ℂ, (LieAlgebra.ad ℂ (ℂ ⊗[ℝ] g) H).eigenspace z) = ⊤)
  (hreal : ∀ z : ℂ, ∀ x : ℂ ⊗[ℝ] g, x ≠ 0 → ⁅H,x⁆ = z • x → z.im = 0)
local notation "pr" => adjointGradingLeviProjection H hA hreal
local notation "N" => adjointGradingRadical H

include hA hreal hH in
theorem stable_radical (p : B →ₐ[ℂ] ℂ) (X : G) (hx : X ∈ N) :
    atPoint p (O).adjoint X ∈ N := by
  let e := atPoint p (O).adjoint
  suffices (N).toSubmodule ≤ (N).toSubmodule.comap e from this hx
  rw [adjointGradingRadical_toSubmodule H hA hreal]
  refine iSup_le fun r ↦ iSup_le fun hr ↦ ?_
  intro Y hy
  apply Submodule.mem_iSup_of_mem r
  apply Submodule.mem_iSup_of_mem hr
  apply Module.End.mem_eigenspace_iff.mpr
  change ⁅H,e Y⁆ = (r:ℂ) • e Y
  have h : ⁅H,Y⁆ = (r:ℂ) • Y := Module.End.mem_eigenspace_iff.mp hy
  have hm := atPoint_lie p (O).adjoint (compact_bracket P u) H Y
  rw [h,map_smul,point_fixes P u H hH] at hm
  exact hm.symm

theorem projection_inclusion :
    (pr).comp (Q).inclusion = (M).inclusion := by
  apply LieHom.ext
  intro D
  exact adjointGradingLeviProjection_left H hA hreal ((M).inclusion D)

/-- The difference between a vector and its projection has strictly
positive degree. Its translate therefore has zero projection. -/
theorem projection_adjoint :
    (pr).toLinearMap.rTensor B ∘ₗ (Q).adjoint.coact =
      (M).adjoint.coact ∘ₗ (pr).toLinearMap := by
  apply colinear_of_algebraicPoints hB
  intro p Y
  let j : (Z) → (q) := fun V ↦ ⟨V.val,adjointCentralizer_le_nonnegative H V.property⟩
  have hj (V : Z) : (pr) (j V) = V := adjointGradingLeviProjection_left H hA hreal V
  have he (X : q) (V : Z) : (pr) X = V ↔ X.val - V.val ∈ N := by
    have h := adjointGradingLeviProjection_kernel H hA hreal (X - j V)
    rw [map_sub,hj,sub_eq_zero] at h
    exact h
  apply (he _ _).mpr
  have h := stable_radical P u H hH hA hreal p _ ((he Y ((pr) Y)).mp rfl)
  have hq : atPoint p (O).adjoint Y.val = (atPoint p (Q).adjoint Y).val :=
    atPoint_natural p (q).incl.toLinearMap (parabolic_adjoint P u H hB hH) Y
  have hz : atPoint p (O).adjoint ((pr) Y).val =
      (atPoint p (M).adjoint ((pr) Y)).val :=
    atPoint_natural p (Z).incl.toLinearMap (levi_adjoint P u H hB hH) ((pr) Y)
  rw [map_sub,hq,hz] at h
  exact h

end ClassicalFPP.OrdinaryGrading
