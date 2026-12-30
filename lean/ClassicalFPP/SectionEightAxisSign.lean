import ClassicalFPP.SectionEightSplitParabolic

/-! The half-turn reversing one of the strongly orthogonal directions. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
open SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*r + δ)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "A₀" i:arg => C.splitAxis hd i

theorem axis_sign (i : Fin r) :
    ∃ Y : P.k, ⁅Y.val,⁅Y.val,A₀ i⁆⁆ = -(A₀ i) ∧ ∀ j, j ≠ i → ⁅Y.val,A₀ j⁆ = 0 := by
  let H := ((C.splitCoroot hd i : P.k) : 𝔤)
  let c := Complex.I / 2
  have h : ⁅H,⁅H,A₀ i⁆⁆ = (4:ℂ) • (A₀ i) := by
    have ht := C.split_triple hd i
    have he : ⁅H,C.splitPositive hd i⁆ = 2 • C.splitPositive hd i := ht.lie_h_e_nsmul
    have hf : ⁅H,C.splitNegative hd i⁆ = -(2 • C.splitNegative hd i) := ht.lie_h_f_nsmul
    have hn (X : 𝔤) : ⁅H,-X⁆ = -⁅H,X⁆ := lie_neg H X
    rw [splitAxis,LieRing.lie_add,he,hf]
    simp only [two_smul,LieRing.lie_add,hn,he,hf]
    module
  have hs (X : 𝔤) : ⁅c • H,X⁆ = c • ⁅H,X⁆ := smul_lie c H X
  have ht (X : 𝔤) : ⁅H,c • X⁆ = c • ⁅H,X⁆ := lie_smul c H X
  refine ⟨c • (C.splitCoroot hd i : P.k),?_,?_⟩
  · change ⁅c • H,⁅c • H,A₀ i⁆⁆ = _
    have hc : c * (c * 4) = -1 := by
      unfold c
      linear_combination Complex.I_mul_I
    rw [hs,hs,ht,h,smul_smul,smul_smul, mul_assoc,hc,neg_one_smul]
  intro j hj
  obtain ⟨he,hf⟩ := C.splitCoroot_commute hd j i hj
  have hz : ⁅A₀ j,H⁆ = 0 := by
    unfold H
    rw [splitAxis,add_lie,he,hf,add_zero]
  change ⁅c • H,A₀ j⁆ = 0
  rw [hs,← lie_skew,hz,neg_zero,smul_zero]

def axisSection : (Fin r → ℂ) →ₗ[ℂ] (𝔤) where
  toFun x := ∑ j, x j • A₀ j
  map_add' x y := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' a x := by simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul]

theorem axisSection_apply (x : Fin r → ℂ) :
    C.axisSection hd x = ∑ j, x j • A₀ j := rfl

theorem axisSection_mem [IsKilling ℂ (ℂ ⊗[ℝ] g)] (x : Fin r → ℂ) :
    C.axisSection hd x ∈ P.p := by
  rw [axisSection_apply]
  exact P.p.sum_mem fun j _ ↦ P.p.smul_mem _ ((cartan_noncompact_iff_complexTheta_neg
    (P := P) _).mpr (C.splitAxis_theta hd j))

end ClassicalFPP.SectionEight.StarCoordinates
