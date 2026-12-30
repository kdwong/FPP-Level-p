import ClassicalFPP.SectionEightDiagonalKillingAxes
import ClassicalFPP.SectionEightRealSupport

/-! Coordinates of a compact Cartan element from the Killing form. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 700000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
namespace StarCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} {D : CompactWeightData P} {n : ℕ} (C : StarCoordinates D n)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "o₀" => opposite (n := n)
local notation "M" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix (o₀))
local notation "E" i:arg => ((C.axes i).val.val : 𝔤)
local notation "B" => killingForm ℂ (𝔤)

theorem axes_expansion (X : D.h) :
    X.val.val = ∑ i, C.coords X i • (E i) := by
  let f : D.h →ₗ[ℂ] (𝔤) := P.k.incl.toLinearMap.comp D.h.incl.toLinearMap
  have hf := congrArg f (C.axes.sum_repr X)
  rw [map_sum] at hf
  refine hf.symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [map_smul,← C.basis_apply]
  change C.axes.repr X i • f (C.axes i) = C.axes.dualBasis i X • f (C.axes i)
  rw [Module.Basis.dualBasis_apply]

theorem killing_axis (o : Fin n) (X : D.h) (i : Fin n) :
    B X.val.val (E i) = C.coords X i * B (E o) (E o) := by
  rw [C.axes_expansion X,map_sum,LinearMap.sum_apply,Finset.sum_eq_single i]
  · rw [map_smul,LinearMap.smul_apply,smul_eq_mul,C.killing_diagonal i o]
  · intro j _ h
    rw [map_smul,LinearMap.smul_apply,C.killing_off_diagonal h,smul_zero]
  simp

theorem killing_axis_ne_zero (hD : D.HasKillingNorm) (o : Fin n) : B (E o) (E o) ≠ 0 := by
  obtain ⟨_,_,h⟩ := hD.2
  obtain ⟨X,hX,_⟩ := h (C.basis o)
  have he := hX (C.axes o)
  rw [C.basis_axes,if_pos rfl,C.killing_axis o X o] at he
  intro hz
  rw [hz,mul_zero] at he
  exact one_ne_zero he

theorem compact_axis_imaginary (hD : D.HasKillingNorm) (i : Fin n) :
    complexificationConjugation g (E i) = -(E i) := by
  have h : C.diagonalElement (Pi.single i 1) = C.axes i := by
    apply C.coords.injective
    ext j : 1
    rw [← C.basis_apply,← C.basis_apply,C.diagonalElement_apply,C.basis_axes]
    by_cases hij : i = j
    · subst j; simp
    · simp [Pi.single_apply,hij,Ne.symm hij]
  have hh := C.axis_imaginary hD (.inl i)
  rwa [← C.diagonal_axis,C.phi.symm_apply_apply,h] at hh

end StarCoordinates

end ClassicalFPP.SectionEight
