import ClassicalFPP.SectionEightInducingTrace
import ClassicalFPP.SectionEightAxisLevi

/-! Evaluation of the normalized inducing character on the real split axes. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
open RationalComodule Langlands.HarishChandra CategoryTheory DualTraceFamilies
open SectionNine
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*(r+1) + δ)
  {z : Fin n → ℝ} (T : DiagonalChamber C z) (hδ : δ ≤ 1)
  (t : ℂ) (x : Fin (r+1) → ℝ)

local notation "I" => Fin (r+1)
local notation "q" => C.splitParabolic hd
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "H" => C.splitElement hd
local notation "L" => C.defining


theorem residual_trace_axis (i : I) :
    C.residualTrace hd t (C.splitAxis hd i) = 0 := by
  have hk : C.residualElement hd ∈ P.k := by
    refine P.k.toSubmodule.sub_mem (C.scalarElement : P.k).property ?_
    exact P.k.toSubmodule.sum_mem fun j _ ↦ (C.splitCoroot hd j : P.k).property
  have h : C.axial hd (C.residualElement hd) i = 0 :=
    congrFun (C.axial_compact hd ⟨_,hk⟩) i
  rw [C.axial_apply,div_eq_zero_iff] at h
  rw [residualTrace,LinearMap.smul_apply,tracePair_symm L,
    h.resolve_right (by norm_num),smul_zero]

theorem inducing_axis (i : I) :
    C.inducingDifferential hd T hδ t x (C.parabolicAxis hd i) =
      2 * shiftedExponent δ x i := by
  change tracePair L (C.inducingElement hd t x) (C.splitAxis hd i) = _
  rw [inducingElement,map_add (tracePair L),LinearMap.add_apply,
    C.direction_axis,map_smul (tracePair L),LinearMap.smul_apply]
  exact (congrArg (fun a ↦ 2 * shiftedExponent δ x i + a)
    (C.residual_trace_axis hd t i)).trans (add_zero _)

end ClassicalFPP.SectionEight.StarCoordinates
