import ClassicalFPP.PairedRealSpan

/-! Reality of the coordinates of a real parameter for a paired
root system, including the case with short roots. -/
noncomputable section
open Module LieAlgebra
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP.SectionSix

variable {E I J V N : Type*} [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [AddCommGroup N] [Module ℂ N] (R : RootPairing J ℂ V N) (e : Basis I ℂ V)
  (he : Set.range R.root = compactRowCoordinateRoots E e)

include he in
theorem paired_root_real_coordinate {x : V} (hx : x ∈ R.rootSpan ℝ) (k : I) :
    (e.repr x k).im = 0 := by
  let f := Complex.imLm.comp ((e.coord k).restrictScalars ℝ)
  have h : R.rootSpan ℝ ≤ LinearMap.ker f := by
    rw [Submodule.span_le,he]
    intro y hy
    change (e.repr y k).im = 0
    rcases hy.2 with ⟨_,i,rfl|rfl⟩|⟨i,j,_,rfl|rfl|rfl⟩
    all_goals simp [Finsupp.single_apply] <;> split_ifs <;> simp
  exact LinearMap.mem_ker.mp (h hx)

end ClassicalFPP.SectionSix
