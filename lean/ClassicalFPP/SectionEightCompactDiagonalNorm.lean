import ClassicalFPP.SectionEightCompactAxisForm

/-! The compact norm on both weight lattices from the Killing form. -/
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

variable (hD : D.HasKillingNorm)
local notation "σ" => complexificationConjugation g

include hD in
theorem killing_norm_coordinates (o : Fin n) (m : Fin n → ℤ) (X : D.h)
    (hX : ∀ Y : D.h, C.weight m Y = B X.val.val Y.val.val) :
    (B X.val.val (σ X.val.val)).re =
      -((B (E o) (E o))⁻¹).re / 4 * ∑ i, (m i : ℝ)^2 := by
  have hc (i : Fin n) : C.coords X i = (m i : ℂ)/2 * (B (E o) (E o))⁻¹ := by
    rw [← div_eq_mul_inv,eq_div_iff (C.killing_axis_ne_zero hD o)]
    rw [← C.killing_axis o X,← C.weight_axes, hX]
  have hσ : σ X.val.val =
      ∑ i, (starRingEnd ℂ (C.coords X i)) • (-(E i)) := by
    rw [C.axes_expansion X,map_sum]
    simp only [complexificationConjugation_smul,C.compact_axis_imaginary hD]
  rw [hσ,map_sum,Complex.re_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_neg,← hX,C.weight_axes,hc,smul_eq_mul]
  simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.neg_re,
    Complex.neg_im,Complex.div_ofNat_re,Complex.div_ofNat_im,Complex.intCast_re,
    Complex.intCast_im]
  ring

include hD in
/-- A single positive constant converts the squared norm in doubled
diagonal coordinates to the norm in the compact weight datum. -/
theorem compact_norm_coordinates (o : Fin n) :
    ∃ a : ℝ, 0 < a ∧ ∀ m : Fin n → ℤ, D.weightForm (C.weight m) (C.weight m) =
      a * ∑ i, (m i : ℝ)^2 := by
  obtain ⟨c,_,hd⟩ := hD.2
  let a := -c * (-((B (E o) (E o))⁻¹).re / 4)
  have h (m : Fin n → ℤ) : D.weightForm (C.weight m) (C.weight m) =
      a * ∑ i, (m i : ℝ)^2 := by
    obtain ⟨X,hX,hq⟩ := hd (C.weight m)
    rw [hq,C.killing_norm_coordinates hD o m X hX,← mul_assoc]
  refine ⟨a,?_,h⟩
  have hn : C.weight (fun _ ↦ 1) ≠ 0 := by
    intro he
    have hw := C.weight_axes (fun _ ↦ 1) o
    rw [he] at hw
    norm_num at hw
  have hp := D.positive _ hn
  rw [h] at hp
  exact pos_of_mul_pos_left hp (by positivity)

end StarCoordinates

end ClassicalFPP.SectionEight
