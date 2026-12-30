import ClassicalFPP.SectionEightResidualElement
import ClassicalFPP.DualTraceFamilies
import ClassicalFPP.SectionEightBlockStabilizer
import ClassicalFPP.CartanTraceInvariant

/-! The compact character on a wall with positive heights. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
open Areas
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*r + δ)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
open RationalComodule SectionSix
local notation "L" => C.defining
local notation "V₀" => ((C.scalarElement : P.k) : 𝔤)
local notation "T" j:arg => ((C.splitCoroot hd j : P.k) : 𝔤)
local notation "E" j:arg => C.splitPositive hd j
local notation "F" j:arg => C.splitNegative hd j
local notation "A₀" j:arg => C.splitAxis hd j
variable (t : ℂ) (d : Fin r → ℝ) (hp : ∀ j, 0 < d j)

/-- The determinant differential, written using the trace in the
orthogonal representation. -/
def determinantTrace : Module.Dual ℂ (𝔤) := (t / 2) • tracePair L (V₀)

/-- The contribution of the complementary compact coordinate to the
ordinary inducing exponent. -/
def residualTrace : Module.Dual ℂ (𝔤) := (t / 2) • tracePair L (C.residualElement hd)

theorem bracket_block (i : Fin r) :
    ⁅E i,C.blockElement hd d⁆ = (d i:ℂ) • T i := by
  have hs : ⁅E i,∑ j : Fin r, (d j:ℂ) • A₀ j⁆ =
      ∑ j : Fin r, ⁅E i,(d j:ℂ) • A₀ j⁆ :=
    map_sum (LieAlgebra.ad ℂ (𝔤) (E i)) (fun j : Fin r ↦ (d j:ℂ) • A₀ j) Finset.univ
  have hm (z : ℂ) (Y : 𝔤) : ⁅E i,z • Y⁆ = z • ⁅E i,Y⁆ :=
    map_smul (LieAlgebra.ad ℂ (𝔤) (E i)) z Y
  rw [blockElement,hs,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [hm,splitAxis,LieRing.lie_add,lie_self,zero_add,(C.split_triple hd i).lie_e_f]
  intro j _ hj
  rw [hm,(C.splitAxis_commute hd i j hj.symm).1,smul_zero]

include hp in
theorem coroot_trace_zero {Y : 𝔤} (h : ⁅C.blockElement hd d,Y⁆ = 0) (i : Fin r) :
    tracePair L (T i) Y = 0 := by
  have he := tracePair_bracket L (C.blockElement hd d) (E i) Y
  rw [h,map_zero,LinearMap.zero_apply,neg_zero,← lie_skew,C.bracket_block hd d,map_neg,
    LinearMap.neg_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,neg_eq_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (Complex.ofReal_ne_zero.mpr (hp i).ne')

include hp in
/-- Both traces agree on the centralizer of every positive wall
grading. The assertion includes the compact tangent directions of an
adjacent exchange. -/
theorem residualTrace_eq {Y : 𝔤} (h : ⁅C.blockElement hd d,Y⁆ = 0) :
    C.residualTrace hd t Y = C.determinantTrace t Y := by
  rw [residualTrace,determinantTrace,LinearMap.smul_apply,LinearMap.smul_apply,
    residualElement,map_sub,LinearMap.sub_apply,map_sum,LinearMap.sum_apply,
    Finset.sum_eq_zero (fun i _ ↦ C.coroot_trace_zero hd d hp h i),sub_zero]

variable [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
  (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
  (p : (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)
local notation "σ" => atPoint p P.adjoint
variable (hfix : (atPoint p P.adjoint) (C.blockElement hd d) = C.blockElement hd d)

include hp hA hK hfix in
theorem residual_fixed : σ (C.residualElement hd) = C.residualElement hd := by
  have h := C.point_fixes_blocks hd d (fun i ↦ (hp i).le) (fun _ ↦ (1:ℂ))
    (fun _ _ _ ↦ rfl) (fun i h ↦ ((hp i).ne' h).elim) hA hK p hfix
  simp only [one_smul] at h
  have hs : σ (∑ j, A₀ j) = ∑ j, A₀ j := by
    simp only [splitAxis,Finset.sum_add_distrib,map_add,h.1,h.2]
  have hv : σ (V₀) = V₀ := P.adjoint_fixed_of_commutes hA hK _ C.scalarElement_central p
  rw [residualElement,← C.coroot_sum_bracket hd,map_sub,hv,atPoint_lie p P.adjoint
    P.preservesBracket,h.1,hs]

include hp hA hK hfix in
theorem residualTrace_invariant (Y : 𝔤) :
    C.residualTrace hd t (σ Y) = C.residualTrace hd t Y := by
  have he := P.trace_invariant hA hK L p (C.residualElement hd) Y
  rw [C.residual_fixed hd d hp hA hK p hfix] at he
  change tracePair L (C.residualElement hd) (σ Y) = tracePair L (C.residualElement hd) Y at he
  rw [residualTrace,LinearMap.smul_apply,LinearMap.smul_apply,he]

end ClassicalFPP.SectionEight.StarCoordinates
