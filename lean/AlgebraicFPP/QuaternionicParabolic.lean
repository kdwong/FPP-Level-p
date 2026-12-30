import AlgebraicFPP.QuaternionicPositiveCartan
import AlgebraicFPP.TypeACoroot
import AlgebraicFPP.DiagonalInvolution

/-! The ordered compact weight determines a proper parabolic precisely when
some quaternionic angular degree is positive. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeC
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g₀
open ClassicalFPP.SectionSeven ClassicalFPP.SectionEight Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ}
local notation "J" => Fin n ⊕ Fin n

namespace Matrices
variable (C : Matrices D n)

variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
local notation "θ" => complexificationLieEquiv P.theta

theorem stable_cartan : C.fullCartan.h.map (θ).toLieHom = C.fullCartan.h := by
  apply stable_under_cartan_involution
  intro X hX i j hij
  change C.phi (θ X) i j = 0
  have h0 : C.phi X (opposite j) (opposite i) = 0 :=
    hX _ _ (opposite_twice.injective.ne hij.symm)
  rw [C.theta,h0,mul_zero,neg_zero]

theorem grading_negative {μ : Fin n → ℕ} (hne : μ ≠ 0) :
    ∃ α : C.fullCartan.h.root, (α.val (C.grading μ)).re < 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  change μ i ≠ 0 at hi
  obtain ⟨α,hα⟩ := C.fullCoordinates.differences (.inr i) (.inl i) (by simp)
  refine ⟨α,?_⟩
  change (C.fullCartan.rootSystem.root α (C.grading μ)).re < 0
  rw [hα,LinearMap.sub_apply]
  let F := C.matrixRealization.coordinates (C.grading μ)
  change (F.e (.inr i) (C.grading μ) - F.e (.inl i) (C.grading μ)).re < 0
  rw [C.grading_entry,C.grading_entry,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_re]
  simp only [quaternionicGrading,Sum.elim_inr,Sum.elim_inl,if_neg hi]
  linarith [Nat.cast_nonneg (α := ℝ) (μ i)]

theorem grading_flat (μ : Fin n → ℕ) :
    (∀ i j, quaternionicGrading μ i = quaternionicGrading μ j) ↔ μ = 0 := by
  constructor
  · intro h
    funext i
    change μ i = 0
    by_contra hi
    have e := h (.inl i) (.inr i)
    simp only [quaternionicGrading,Sum.elim_inr,Sum.elim_inl,if_neg hi] at e
    linarith [Nat.cast_nonneg (α := ℝ) (μ i)]
  · rintro rfl (i|i) (j|j) <;> simp [quaternionicGrading]

def parabolic (hD : D.HasKillingNorm) {μ : Fin n → ℕ} (hm : Antitone μ)
    (hne : μ ≠ 0) : ProperThetaStableParabolic P
      (compactGradingStabilizer P (C.grading μ).val) :=
  properThetaStableParabolicOfGrading P C.fullCartan (C.grading μ)
    (C.imaginary_diagonal hD (fun i ↦ quaternionicGrading μ (.inl i)))
    (TypeC.diag C.q (fun i ↦ quaternionicGrading μ (.inl i))).val.property
    (C.grading_real μ) (C.grading_adapted hm) (C.grading_negative hne) C.stable_cartan

end Matrices
end TypeC
end ClassicalFPP.SectionNine
