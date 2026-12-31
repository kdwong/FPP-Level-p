import ClassicalFPP.SectionSevenTailWeights
import ClassicalFPP.SectionSixTailCartan
import AlgebraicFPP.PlaneTailWeight
import SharedGK.Modules.Basic

/-! An orientation change has no effect on the retained evaluations. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven

variable {a b ε δ r s : ℕ} {α : Weight a} {β : Weight b}
  {A₀ A₁ g₀ g₁ : Type}
  [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀] [LieAlgebra ℝ g₀]
  [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [CommRing A₁] [HopfAlgebra ℝ A₁] [LieRing g₁] [LieAlgebra ℝ g₁]
  [FiniteDimensional ℝ g₁] [IsSemisimple ℝ g₁]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
  {P₁ : CartanPair A₁ g₁} {D₁ : CompactWeightData P₁}
  {e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h)}
  {f : Basis (Fin r ⊕ Fin s) ℂ (Dual ℂ D₁.h)}
  {p : D.h →ₗ[ℂ] D₁.h} {hr : r ≤ a} {hs : s ≤ b}


theorem TailProjection.unorient (u : PlaneSigns a b ε δ)
    (h : TailProjection (u.basis e) ((u.tail hr hs).basis f) p hr hs) :
    TailProjection e f p hr hs := by
  constructor
  · intro i
    apply LinearMap.ext
    intro H
    have hi := LinearMap.congr_fun (h.left i) H
    rw [LinearMap.comp_apply,PlaneSigns.apply,PlaneSigns.apply] at hi
    exact mul_left_cancel₀ (Units.ne_zero (u.units (.inl (tailIndex hr i)))) hi
  intro i
  apply LinearMap.ext
  intro H
  have hi := LinearMap.congr_fun (h.right i) H
  rw [LinearMap.comp_apply,PlaneSigns.apply,PlaneSigns.apply] at hi
  exact mul_left_cancel₀ (Units.ne_zero (u.units (.inr (tailIndex hs i)))) hi

open private equal_coordinates_of_signed from AlgebraicFPP.SignatureSpinTailWeight

variable [P.pairCoordinates.Presentation] [P₁.pairCoordinates.Presentation]
theorem spin_rows_tail_eval {t : ℕ} {ht : t ≤ b} (s : PlaneSigns a b ε δ)
    (E : Basis (Fin a ⊕ Fin b) ℂ D.h) (F : Basis (Fin r ⊕ Fin t) ℂ D₁.h)
    (i : Fin r ⊕ Fin t) :
    spinRows (s.basis E.dualBasis) α β (E (tailSlots hr ht i)) =
    spinRows ((s.tail hr ht).basis F.dualBasis) (tailWeight α hr) (tailWeight β ht) (F i) := by
  have hx := spin_rows_repr (s.basis E.dualBasis) α β (tailSlots hr ht i)
  have hy := spin_rows_repr ((s.tail hr ht).basis F.dualBasis) (tailWeight α hr) (tailWeight β ht) i
  have he : Sum.elim α β (tailSlots hr ht i) =
      Sum.elim (tailWeight α hr) (tailWeight β ht) i := by cases i <;> rfl
  rw [he] at hx
  have hu : (s.tail hr ht).units i = s.units (tailSlots hr ht i) := by cases i <;> rfl
  have h₂ := equal_coordinates_of_signed s (s.tail hr ht) E.dualBasis F.dualBasis _ _
    (tailSlots hr ht i) i hu (hx.trans hy.symm)
  simpa only [Basis.dualBasis_repr] using h₂

end ClassicalFPP.SectionSeven
