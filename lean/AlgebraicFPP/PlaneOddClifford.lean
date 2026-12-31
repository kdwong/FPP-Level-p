import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneVolumeAxis

/-! An odd orthogonal representation with spin weights extends to the Clifford algebra. -/
noncomputable section
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 410000
namespace ClassicalFPP.SpinClifford

variable {I X : Type} [AddCommGroup X] [Module ℂ X]


attribute [local instance 100] LieRing.ofAssociativeRing


namespace DoubleRotations

variable {R : I → I → End ℂ X} (h : DoubleRotations R) {a b : I}
  (hab : a ≠ b) (hs : R a b * R a b = -1)


include h hab hs in
theorem exists_odd_clifford [Fintype I] (hc : Odd (Fintype.card I)) :
    ∃ F : CliffordAlgebra (form I) →ₐ[ℂ] End ℂ X,
      ∀ i j, i ≠ j → R i j = coordinate F i * coordinate F j := by
  obtain ⟨z,hz,ha⟩ := h.volume_axis hab hs hc
  let g : I → End ℂ X := fun i ↦ if a = i then z else -(z * R a i)
  have hh : g a = z := if_pos rfl
  have he (i) (hi : a ≠ i) : g i = -(z * R a i) := if_neg hi
  have h₁ (i) (hi : a ≠ i) : z * g i = R a i := by
    rw [he _ hi,mul_neg,←mul_assoc,hz,neg_one_mul,neg_neg]
  have h₂ (i) (hi : a ≠ i) : g i = R a i * z := by rw [he _ hi,ha _ hi,neg_neg]
  have hm (i j) (hi : a ≠ i) (hj : a ≠ j) : g i * g j = R a i * R a j := by
    rw [h₂ _ hi,mul_assoc,h₁ _ hj]
  have hs' (i) : g i * g i = -1 := by
    by_cases hi : a = i
    · subst i; rw [hh,hz]
    exact (hm _ _ hi hi).trans (h.pivot_square hab hs hi)
  have he' (i j) (hij : i ≠ j) : g i * g j = R i j := by
    by_cases hi : a = i
    · subst i; rw [hh,h₁ _ hij]
    by_cases hj : a = j
    · subst j; rw [hh,h₂ _ hi,mul_assoc,hz,mul_neg_one,h.neg _ _ hi]
    exact (hm _ _ hi hj).trans (h.pivot_mul hab hs hi hj hij)
  have hanti (i j) (hij : i ≠ j) : g i * g j = -(g j * g i) := by
    rw [he' i j hij,he' j i hij.symm,h.neg _ _ hij,neg_neg]
  obtain ⟨F,hF⟩ := lift_negative_coordinates g hs' hanti
  exact ⟨F,fun i j hij ↦ by rw [hF,hF,he' i j hij]⟩

include h hab hs in
/-- For a spin weight it suffices to know the spectrum of a single doubled plane rotation. -/
theorem plane_action [Fintype I] (hc : Odd (Fintype.card I)) :
    ∃ F : CliffordAlgebra (form I) →ₐ[ℂ] End ℂ X,
      ∀ i j, i ≠ j → R i j = (2 : ℂ) • SectionSeven.planeJ F i j := by
  obtain ⟨F,hF⟩ := h.exists_odd_clifford hab hs hc
  refine ⟨F,fun i j hij ↦ ?_⟩
  rw [hF _ _ hij,SectionSeven.planeJ,rotation,neg_smul,neg_neg,smul_smul]
  norm_num

#print axioms plane_action
end DoubleRotations
end ClassicalFPP.SpinClifford
