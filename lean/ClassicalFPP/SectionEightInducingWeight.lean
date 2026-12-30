import ClassicalFPP.SectionEightPlaneAverages
import ClassicalFPP.SectionEightOrdinaryBorel
import ClassicalFPP.SectionEightInducingAxis
import ClassicalFPP.SectionEightDeterminantAction

/-! Computation of the inducing weight after simultaneous Cayley transformation. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.DiagonalChamber

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P}
  {n r δ : ℕ} {C : StarCoordinates D n} {x : Fin n → ℝ} (T : DiagonalChamber C x)
local notation "𝔤" => ℂ ⊗[ℝ] g
open StarCoordinates
variable (hd : n = 2*(r+1) + δ)
local notation "a" i:arg => planeFirst hd i
local notation "b" i:arg => planeSecond hd i
local notation "E₀" i:arg => C.splitPositive hd i
local notation "F₀" i:arg => C.splitNegative hd i
local notation "H₀" i:arg => T.embed (C.splitCoroot hd i)
local notation "A₀" i:arg => C.splitAxis hd i
variable (hδ : δ ≤ 1) (t : ℂ) (ξ : Fin (r+1) → ℝ)
local notation "I" => Fin (r+1)
local notation "q" => C.splitParabolic hd
local notation "H" => T.element (splitHeight (r+1))

open DualTraceFamilies

/-- The ordinary inducing weight before subtracting the full half-sum. -/
def inducingWeight : Module.Dual ℂ T.cartan.h :=
  t • (∑ i, T.basis i) +
    ∑ j, (shiftedExponent δ ξ j - t) • T.planeSum hd j

theorem cartan_determinant (Z : T.cartan.h) :
    C.determinantTrace t Z.val = t * ∑ i, T.basis i Z := by
  obtain ⟨V,rfl⟩ := T.embed.surjective Z
  change C.determinantTrace t ((V : P.k) : 𝔤) = t * ∑ i, T.basis i (T.embed V)
  simp only [C.determinant_diagonal,T.basis_apply,T.embed.symm_apply_apply,C.basis_apply]

theorem coroot_determinant (j : I) :
    C.determinantTrace t (H₀ j).val = 2*t := by
  rw [T.cartan_determinant]
  simp only [splitCoroot,T.basis_coroot,Finset.sum_add_distrib]
  norm_num [mul_comm]

variable (U : (ℂ ⊗[ℝ] g) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] g))
  (hu : ∀ j, U (C.splitAxis hd j) = ((C.splitCoroot hd j : P.k) : ℂ ⊗[ℝ] g))
  (hU : U (C.splitElement hd) = (T.element (splitHeight (r+1))).val)
  (hv : ∀ v : ℂ ⊗[ℝ] g, (∀ j, ⁅C.splitPositive hd j,v⁆ = 0 ∧
    ⁅C.splitNegative hd j,v⁆ = 0) → U v = v)

include hδ hu hU hv in
theorem cayley_inducing_weight (Z : T.cartan.h) :
    splitExponent δ ξ (C.axial hd (U.symm Z.val)) +
      C.residualTrace hd t (U.symm Z.val) = T.inducingWeight hd t ξ Z := by
  let L := tracePair C.defining (C.inducingElement hd t ξ)
  let f : Module.Dual ℂ T.cartan.h :=
    (L.comp U.symm.toLinearEquiv.toLinearMap - C.determinantTrace t).comp T.cartan.h.incl.toLinearMap
  have hf (V : T.cartan.h) : f V = L (U.symm V.val) - C.determinantTrace t V.val := rfl
  have hzero (V : T.cartan.h) (hV : ∀ j, ⁅E₀ j,V.val⁆ = 0 ∧ ⁅F₀ j,V.val⁆ = 0) : f V = 0 := by
    have he : U.symm V.val = V.val := U.symm_apply_eq.mpr (hv V.val hV).symm
    have hp := T.ordinary_cartan_mem hd U hU V
    rw [he] at hp
    have hk : V.val ∈ P.k := (SectionSix.cartan_compact_iff_complexTheta_fixed P _).mpr (T.fixed V)
    rw [hf,he,sub_eq_zero]
    exact C.inducing_compact hd T hδ t ξ ⟨V.val,hp⟩ hk
  have hax (j : I) : f (H₀ j) = 2 * shiftedExponent δ ξ j - 2*t := by
    have he : U.symm (H₀ j).val = A₀ j := U.symm_apply_eq.mpr (hu j).symm
    rw [hf,he,T.coroot_determinant]
    exact congrArg (· - 2*t) (C.inducing_axis hd T hδ t ξ j)
  have h := T.planeSum_expansion hd f hzero Z
  rw [hf,T.cartan_determinant] at h
  rw [← C.inducing_trace,inducingWeight,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    LinearMap.sum_apply,LinearMap.sum_apply]
  change L (U.symm Z.val) = _
  rw [sub_eq_iff_eq_add.mp h,add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hax,LinearMap.smul_apply,smul_eq_mul]
  ring

end ClassicalFPP.SectionEight.DiagonalChamber
