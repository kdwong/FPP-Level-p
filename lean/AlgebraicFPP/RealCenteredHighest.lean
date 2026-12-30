import SharedGK.Modules.Basic
import AlgebraicFPP.RealEvenChamber
import AlgebraicFPP.RealFinalReflection
import ClassicalFPP.PositiveRootSubalgebraSigns

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeBD
open Rows TypeC
variable {n : ℕ} {a b : Fin n → ℝ} {μ : Fin n → ℕ} {i j : Fin n}
variable {odd : Bool} {v r : Fin n → ℝ} {m : ℕ}
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g₀
attribute [local instance 100] LieRing.ofAssociativeRing
open Matrix
local notation "J" => Fin odd.toNat ⊕ Fin n ⊕ Fin n
namespace Matrices

variable (M : Matrices D (m+1) false)


/-- Setting the last coordinate to zero does not change the compact
positive system of type D. -/
theorem centered_signs (α : D.h.root) :
    0 < (α.val D.positiveElement).re ↔ 0 < (α.val M.centeredElement).re := by
  refine ⟨M.centered_positive α, fun h ↦ ?_⟩
  rcases (D.regular α).lt_or_gt with hn|hp
  · obtain ⟨β,hβ⟩ := BottomLayerCartan.exists_opposite_compactRoot α
    have he (X : D.h) : (β.val X).re = -(α.val X).re := by
      change ((β.val.toLinear : Module.Dual ℂ D.h) X).re = _
      rw [hβ,LinearMap.neg_apply,Complex.neg_re]
      rfl
    have ht := M.centered_positive β (by rw [he]; exact neg_pos.mpr hn)
    rw [he] at ht
    exact (not_lt_of_ge (neg_pos.mp ht).le h).elim
  · exact hp

theorem centered_positive_algebra :
    positiveRootSubalgebra D.h M.centeredElement = positiveRootSubalgebra D.h D.positiveElement := by
  apply LieSubalgebra.toSubmodule_injective
  have inc (U V : D.h) (hs : ∀ α : D.h.root, 0 < (α.1 U).re → 0 < (α.1 V).re) :
      (positiveRootSubalgebra D.h U).toSubmodule ≤
      (positiveRootSubalgebra D.h V).toSubmodule := by
    simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun χ ↦ iSup_le fun hχ ↦ ?_
    by_cases hspace : rootSpace D.h (χ : D.h → ℂ) = ⊥
    · simp [hspace]
    have hχ0 : χ ≠ 0 := by
      intro he
      simp [he] at hχ
    let w : Weight ℂ D.h P.k := ⟨χ, hspace⟩
    have hw : w.IsNonZero := fun he ↦ hχ0 (DFunLike.coe_injective he)
    let α : D.h.root := ⟨w, by simpa [LieSubalgebra.root] using hw⟩
    have hα : 0 < (α.1 V).re := hs α hχ
    exact le_iSup_of_le χ (le_iSup_of_le hα le_rfl)
  exact le_antisymm (inc _ _ fun α ↦ (M.centered_signs α).mpr)
    (inc _ _ fun α ↦ (M.centered_signs α).mp)

theorem centered_highest {δ : CompactType A₀} {μ : Module.Dual ℂ D.h}
    (h : D.IsHighestWeight δ μ) : M.centeredData.IsHighestWeight δ μ := by
  unfold CompactWeightData.IsHighestWeight at h ⊢
  dsimp only [centeredData]
  rw [M.centered_positive_algebra]
  exact h

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
