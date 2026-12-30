import ClassicalFPP.SectionSevenTailWeights
import ClassicalFPP.SectionSixTailCartan
import AlgebraicFPP.OrthogonalPlaneSigns

/-! Restriction of signed compact coordinates to an orthogonal tail. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionSix

variable {a b r s ε δ : ℕ}

def RowSigns.tail (u : RowSigns a ε) (hr : r ≤ a) : RowSigns r ε where
  flip i := u.flip (tailIndex hr i)
  terminal i hi := by
    obtain ⟨he,h⟩ := u.terminal (tailIndex hr i) hi
    change a - r + i.val + 1 = a at h
    exact ⟨he,by omega⟩

def PlaneSigns.tail (u : PlaneSigns a b ε δ) (hr : r ≤ a) (hs : s ≤ b) :
    PlaneSigns r s ε δ := ⟨u.top.tail hr,u.bottom.tail hs⟩

end ClassicalFPP.SectionSix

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

theorem TailProjection.oriented (h : TailProjection e f p hr hs) (u : PlaneSigns a b ε δ) :
    TailProjection (u.basis e) ((u.tail hr hs).basis f) p hr hs := by
  constructor
  · intro i
    apply LinearMap.ext
    intro H
    rw [LinearMap.comp_apply,PlaneSigns.apply,PlaneSigns.apply]
    have hi := LinearMap.congr_fun (h.left i) H
    rw [LinearMap.comp_apply] at hi
    exact congrArg (fun z : ℂ ↦ u.units (.inl (tailIndex hr i)) • z) hi
  intro i
  apply LinearMap.ext
  intro H
  rw [LinearMap.comp_apply,PlaneSigns.apply,PlaneSigns.apply]
  have hi := LinearMap.congr_fun (h.right i) H
  rw [LinearMap.comp_apply] at hi
  exact congrArg (fun z : ℂ ↦ u.units (.inr (tailIndex hs i)) • z) hi

theorem TailProjection.integral (h : TailProjection e f p hr hs) : TailCartan e f hr hs p :=
  ⟨fun i H ↦ LinearMap.congr_fun (h.left i) H,fun i H ↦ LinearMap.congr_fun (h.right i) H⟩

end ClassicalFPP.SectionSeven
