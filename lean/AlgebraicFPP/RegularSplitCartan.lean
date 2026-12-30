import AlgebraicFPP.OrdinarySplitGrading
import AlgebraicFPP.CartanAdjointRoots
import AlgebraicFPP.Symplectic.RegularCartan
import ClassicalFPP.PositiveGradingBorel

/-! A regular real split element determines a positive Cartan stable
under the compact adjoint. Its Borel lies in the ordinary parabolic. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct Classical
namespace ClassicalFPP.OrdinaryGrading
open InnerConjugacy
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 940000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] (P : CartanPair A g) (H : ℂ ⊗[ℝ] g)

variable (hr : complexificationConjugation g H = H)
  (hp : complexificationLieEquiv P.theta H = -H)
  (C : PositiveCartan (ℂ ⊗[ℝ] g)) (hc : C.positiveElement.val = H)

include hr hp hc

theorem regular_split_stable : P.StableCartan C := by
  have hreg : H ∈ regularSet C.h := by
    refine ⟨C.positiveElement,fun a h ↦ C.regular a ?_,hc⟩
    rw [h,Complex.zero_re]
  have he : P.compactAdjoint H = H := by
    rw [CartanPair.compactAdjoint,hr,hp,neg_neg]
  intro T
  apply (regular_centralizer C.h hreg _).mpr
  have ht := (regular_centralizer C.h hreg T.val).mp T.property
  have hb := P.compactAdjoint_bracket H T.val
  have h0 : P.compactAdjoint 0 = 0 := by simp [CartanPair.compactAdjoint]
  rw [ht,h0,he] at hb
  exact neg_eq_zero.mp hb.symm

theorem regular_split_positive :
    positiveRootSubalgebra C.h C.positiveElement ≤ nonnegativeAdjointSubalgebra H := by
  rw [← hc]
  refine C.positive_le_nonnegativeAdjoint C.positiveElement ?_ (fun _ h ↦ h.le)
  intro a
  obtain ⟨v,hv,hne⟩ := a.val.exists_ne_zero
  apply eigenvalues_real P H hr hp _ v hne
  rw [← hc]
  exact IsKilling.lie_eq_smul_of_mem_rootSpace hv C.positiveElement

end ClassicalFPP.OrdinaryGrading
