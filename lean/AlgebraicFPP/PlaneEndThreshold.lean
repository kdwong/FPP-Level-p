import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneEndEvaluation

/-! The reverse transition on the exceptional odd-spin branch. -/
noncomputable section
open Module ClassicalFPP.SpinClifford
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 750000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.PlaneEnd

variable {I : Type} [Fintype I] {X W : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup W] [Module ℂ W]
variable {F : CliffordAlgebra (form I) →ₐ[ℂ] End ℂ X} {D : Finset I} {E : End ℂ W} {K : I → I → End ℂ W} {θ q : ℂ}
    {p : X →ₗ[ℂ] W} {L : I → End ℂ W}


variable {V : Type} [AddCommGroup V] [Module ℂ V] {φ : W →ₗ[ℂ] V}
    {i j : I} {b k : ℕ} {x : ℂ} {s : X}

variable (hθ : θ * θ = -1) (hi : i ∈ D) (hj : j ∈ D) (hij : i ≠ j)
    (hD : D.card = 2*b+1)
    (hp : Row F D E K θ ((k:ℂ)+1/2) p) (he : Evaluation D E K θ L φ i j b x)

include hθ hij in
theorem opposite_spinor (hz : isotropic F i j (-θ) s = 0) :
    isotropic F i j θ (coordinate F i s) = 0 := by
  have hθ' : -θ * -θ = -1 := by rw [neg_mul_neg,hθ]
  rw [isotropic,LinearMap.add_apply,LinearMap.smul_apply,coordinate_square_apply,
    coordinate_anti F hij.symm,coordinate_pair hθ' hz,map_smul,coordinate_square_apply,
    neg_smul]
  simp only [smul_neg,neg_neg,smul_smul,hθ]
  module

include hθ hi hj hij hD hp he

theorem reverse_value (hz : isotropic F i j θ s = 0) :
    φ (lower F D L p s) = (2*x-k) • φ (p (coordinate F i s)) := by
  let R := (D.erase i).erase j
  have hj' : j ∈ D.erase i := Finset.mem_erase.mpr ⟨hij.symm,hj⟩
  have hR : (R.card:ℂ)+1 = 2*b := by
    have h : R.card + 1 = 2*b := by
      unfold R
      rw [Finset.card_erase_of_mem hj',Finset.card_erase_of_mem hi,hD]
      have h2 := Finset.one_lt_card.mpr ⟨i,hi,j,hj,hij⟩
      omega
    exact_mod_cast h
  have hs : ∑ a ∈ R, φ (L a (p (coordinate F a s))) =
      (R.card:ℂ) • (-φ (p (coordinate F i s))) := by
    rw [Nat.cast_smul_eq_nsmul ℂ]
    rw [← Finset.sum_const]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    obtain ⟨haj,ha⟩ := Finset.mem_erase.mp ha
    obtain ⟨hai,ha⟩ := Finset.mem_erase.mp ha
    exact residual_value hθ hi hj hp he hz a ha hai haj
  rw [lower_apply,map_sum,← Finset.add_sum_erase _ _ hi,
    ← Finset.add_sum_erase _ _ hj',← add_assoc,paired_value hθ hi hj hij hp he hz,hs,← hR]
  module

theorem reverse (hz : isotropic F i j (-θ) s = 0) :
    φ (lower F D L p (coordinate F i s)) = (k-2*x) • φ (p s) := by
  rw [reverse_value hθ hi hj hij hD hp he (opposite_spinor hθ hij hz),
    coordinate_square_apply,map_neg,map_neg]
  module

#print axioms reverse
end ClassicalFPP.SectionSeven.PlaneEnd
