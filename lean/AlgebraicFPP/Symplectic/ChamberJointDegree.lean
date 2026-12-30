import AlgebraicFPP.Symplectic.ChamberJointHighest
import ClassicalFPP.SectionFiveQuaternionicTotalWeights

/-! The compact degree of a joint highest vector of first weight one. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Representation UniversalEnvelopingAlgebra
open Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open scoped TensorProduct BigOperators Quaternion DirectSum Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option maxRecDepth 4000
set_option maxHeartbeats 980000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive.Chamber
attribute [local instance 100] LieRing.ofAssociativeRing


theorem joint_first_degree {m : ℕ} {T : Type} [AddCommGroup T] [Module ℂ T]
    (R : (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ × LieAlgebra.Symplectic.sp (Fin 1) ℂ)
      →ₗ⁅ℂ⁆ Module.End ℂ T) (r : ℕ) (u : T)
    (hp : ∀ H : minusculeCartan (I := Fin (m + 1)), R ((endPositiveStandardEquiv m) H.val,0) u =
      minusculeSignedWeight (.inl (0 : Fin (m + 1))) H • u)
    (hn : ∀ H : minusculeCartan (I := Fin 1), R (0,H.val) u =
      minusculeRowWeight (fun _ : Fin 1 ↦ (r : ℂ)) H • u) :
    R ((minusculeDiagonal (fun _ : Fin (1 + m) ↦ (1 : ℂ))).val,
      (minusculeDiagonal (fun _ : Fin 1 ↦ (1 : ℂ))).val) u = ((1 + r : ℕ) : ℂ) • u := by
  let ξ : Weight (m + 1) := Pi.single 0 1
  have hweight : minusculeRowWeight (fun j : Fin (m + 1) ↦ (ξ j : ℂ)) =
      minusculeSignedWeight (.inl (0 : Fin (m + 1))) := by
    simp [ξ, minusculeRowWeight, minusculeSignedWeight, Pi.single_apply, ite_smul]
  have hc (H : minusculeCartan (I := Fin (m + 1))) :
      R ((endPositiveStandardEquiv m) H.val,0) u =
        minusculeRowWeight (fun j ↦ (ξ j : ℂ)) H • u := by
    rw [hweight]
    exact hp H
  let H₁ := (minusculeDiagonal (fun _ : Fin (1 + m) ↦ (1 : ℂ))).val
  let H₂ := minusculeDiagonal (fun _ : Fin 1 ↦ (1 : ℂ))
  have hP : R (H₁, 0) u = ((1 : ℕ) : ℂ) • u := by
    have h := hPositiveTotalAction R ξ u hc
    have hsum : (∑ i, ξ i) = 1 := by simp [ξ]
    rw [hsum] at h
    exact h
  have hQ : R (0, H₂.val) u = (r : ℂ) • u := by
    have h := hn H₂
    simp only [H₂, minusculeRowWeight_diagonal, mul_one, Fin.sum_univ_one] at h
    exact h
  have he : (H₁, H₂.val) = (H₁, 0) + (0, H₂.val) :=
    Prod.ext (add_zero _).symm (zero_add _).symm
  exact add_cartan_degrees R.toLinearMap (u := u) (d := 1) (b := r) he hP hQ

end ClassicalFPP.SectionFive.Chamber
