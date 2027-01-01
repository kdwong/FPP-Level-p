import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneMatrixChambers
import AlgebraicFPP.IntegralBorelFunctional
import AlgebraicFPP.ChamberParameter
import AlgebraicFPP.Symplectic.ChamberAlignment

/-! The Borel subalgebra used to evaluate the ordinary coefficient of Lemma 6.3. -/
noncomputable section
open LieModule Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open OrdinaryInduction SectionSeven.PlaneRotation RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
open SectionSeven SectionSeven.SignedOrder
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
namespace SplitMatrices
variable (F : SplitMatrices P r J) (a : Grade r)

local notation "G" => ℂ ⊗[ℝ] g
local notation "κ" => killingForm ℂ (G)
local notation "B" => rationalStabilizerCoordinate P.adjoint (F.H a.val)
local notation "u" => rationalStabilizerRestriction P.adjoint (F.H a.val)
local notation "W" => SRV.elementCentralizer (F.H a.val)


theorem two_step_cartan (K : G) (hk : P.compactAdjoint K = K)
    (hk' : K ∈ (W)) (p : LieSubalgebra ℂ (G)) (he : p = nonnegativeAdjointSubalgebra (F.H a.val)) :
    ∃ (C : PositiveCartan (G)) (s k : C.h), s.val = F.H a.val ∧ k.val = K ∧ C.h ≤ p ∧
      positiveRootSubalgebra C.h C.positiveElement ≤ p ∧ (∀ i, F.axis i ∈ C.h) ∧
      ∀ α : C.h.root, 0 < (α.val C.positiveElement).re → (α.val s).re = 0 →
        0 ≤ (α.val k).re := by
  have hz (z) : F.H z ∈ (W) := by
    change ⁅F.H a.val,F.H z⁆ = 0
    rw [← lie_skew]
    exact (congrArg Neg.neg (show ⁅F.H z,F.H a.val⁆ = 0 from
      F.centralizer a z (show F.H a.val ∈ (W) from lie_self _))).trans neg_zero
  obtain ⟨h,hH,hb,_⟩ := P.cartan_containing (insert K (Set.range F.H))
    (by
      rintro _ (rfl|⟨z,rfl⟩)
      · exact hk
      rw [CartanPair.compactAdjoint,F.real,F.split,neg_neg])
    (by
      rintro x hx y hy
      rcases hx with h|⟨i,h⟩ <;> subst x <;> rcases hy with h|⟨j,h⟩ <;> subst y
      · exact lie_self _
      · rw [← lie_skew,show ⁅F.H j, K⁆ = 0 from F.centralizer a j hk',neg_zero]
      · exact F.centralizer a i hk'
      exact F.centralizer a i (hz j))
  let H : h := ⟨F.H a.val,hb (.inr ⟨_,rfl⟩)⟩
  let u₁ : h := ⟨K,hb (Set.mem_insert _ _)⟩
  obtain ⟨Y,hY,hy⟩ := chamber_two_steps h H u₁
  let C : PositiveCartan (G) := {h := h, positiveElement := Y, regular := hY}
  have hsub : C.h ≤ p := he.symm ▸ C.cartan_le_nonnegativeAdjoint H
  refine ⟨C,H,u₁,rfl,rfl,hsub,?_,fun i ↦ hb (.inr ⟨Pi.single i 1,rfl⟩),
    fun α hα ↦ (hy α hα).2⟩
  rw [he]
  apply C.positive_le_nonnegativeAdjoint H _ fun α hα ↦ (hy α hα).1
  intro α
  obtain ⟨v,hv,hne⟩ := α.val.exists_ne_zero
  exact eigenvalues_real P _ (F.real _) (F.split _) _ v hne
    (IsKilling.lie_eq_smul_of_mem_rootSpace hv H)

#print axioms two_step_cartan
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
