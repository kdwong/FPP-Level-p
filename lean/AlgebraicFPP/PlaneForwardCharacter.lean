import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneRegularCone
import AlgebraicFPP.PlaneKillingCoroot

/-! The value of the differential of the normalized character on a crossed coroot. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven.Axes
attribute [local instance 100] LieRing.ofAssociativeRing

open SectionSeven.SignedOrder
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]
namespace SplitMatrices
variable (F : SplitMatrices P r J)
local notation "G" => ℂ ⊗[ℝ] g
local notation "κ" => killingForm ℂ (G)


open SectionSeven OrdinaryInduction
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [P.pairCoordinates.Presentation] {F}
    (hs : ∀ i, F.axis i ≠ 0)
    (ho : ∀ i j, i ≠ j → killingForm ℂ (ℂ ⊗[ℝ] g) (F.axis i) (F.axis j) = 0)
    {n : ℂ} (hn : ∀ i, killingForm ℂ (ℂ ⊗[ℝ] g) (F.axis i) (F.axis i) = n)
    {k : ℝ} {β : (Fin r → ℝ) → ℝ} {a b : Grade r} {z : Fin r → ℝ}
    {B : Type} [CommRing B] [HopfAlgebra ℂ B]
    {l : Type} [LieRing l] [LieAlgebra ℂ l]
    {Q : GKCoordinates B l} [Q.Presentation]
    {N : NormalizedData P.pairCoordinates Q}
    (χ : PairCharacter N.parabolicData.parabolicPair)
    (hχ : ∀ X, χ.differential X =
      (k:ℂ) * n⁻¹ * killingForm ℂ (ℂ ⊗[ℝ] g) (F.H z) X.val)

local notation "pN" => N.parabolicData.parabolic
theorem mem_common_flag (a : Grade r) (w y : Fin r → ℝ)
    (N : NormalizedData P.pairCoordinates Q)
    (he : N.parabolicData.parabolic = nonnegativeAdjointSubalgebra (F.H w)) :
    F.H y ∈ N.parabolicData.parabolic := by
  have hy : F.H y ∈ SRV.elementCentralizer (F.H a.val) := by
    change ⁅F.H a.val, F.H y⁆ = 0
    rw [← lie_skew]
    exact (congrArg Neg.neg (show ⁅F.H y, F.H a.val⁆ = 0 from
      F.centralizer a y (show F.H a.val ∈ SRV.elementCentralizer (F.H a.val) from lie_self _))).trans
        neg_zero
  have hz : ⁅F.H w, F.H y⁆ = 0 := F.centralizer a w hy
  rw [he]
  apply ((F.axes w).mem_iff F.faithful _).mpr
  intro i j hij
  exact (F.axes w).eigen_block (c := 0) (by rw [← F.L.map_lie,hz,map_zero,Complex.ofReal_zero,zero_smul])
    i j (sub_neg.mpr hij).ne

include hs ho hn hχ in
theorem Joint.forward (h : F.Joint β) (hk : 0 < k)
    (ha : 0 < β a.val) (hb : β b.val < 0) (hf : Forward z a b)
    (w : Fin r → ℝ)
    (he : N.parabolicData.parabolic = nonnegativeAdjointSubalgebra (F.H w)) :
    ∃ v : pN, v.val = F.H (corootOf β) ∧
    χ.differential v = (corootValue k β z:ℂ) ∧ 0 ≤ corootValue k β z ∧
      (corootValue k β z = 0 ↔ β z = 0) := by
  have hc : 0 < k * (2 / squareNorm β) :=
    mul_pos hk (div_pos (by norm_num) (h.positive ha))
  let v : pN := ⟨F.H (corootOf β),mem_common_flag a w _ N he⟩
  have hv : v.val = F.H (corootOf β) := rfl
  refine ⟨v,hv,?_⟩
  rw [hχ,hv,h.parabolic_value hs ho hn ha]
  rw [corootValue,h.eval_coroot,Complex.ofReal_re]
  exact ⟨rfl,mul_nonneg hc.le (hf.all_relative h.relative ha hb),
    mul_eq_zero.trans (or_iff_right hc.ne')⟩

#print axioms Joint.forward
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
