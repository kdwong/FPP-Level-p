import AlgebraicFPP.CompactRootCoarsening
import AlgebraicFPP.OrthogonalCoarsening
import AlgebraicFPP.PlaneComponent
import ClassicalFPP.SignedRowRoots
import AlgebraicFPP.OrthogonalPlaneSigns

/-! Coarsening when the restrictions of the roots are signed row roots. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open SectionSeven

theorem PlaneSigns.coordinate_roots {a b ε δ : ℕ} (s : PlaneSigns a b ε δ)
    {H : Type} [AddCommGroup H] [Module ℂ H]
    (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ H)) (E : Type) :
    compactRowCoordinateRoots E (s.basis e) = compactRowCoordinateRoots E e := by
  let r : (Fin a ⊕ Fin b) → Bool := Sum.elim s.top.flip s.bottom.flip
  have hs : ⇑(s.basis e) = fun i ↦ if r i then -e i else e i := by
    funext i
    apply LinearMap.ext
    intro Y
    rw [PlaneSigns.apply]
    cases i with
    | inl i =>
      cases hf : s.top.flip i <;>
        simp [r,PlaneSigns.units,RowSigns.unit,hf,Units.smul_def]
    | inr i =>
      cases hf : s.bottom.flip i <;>
        simp [r,PlaneSigns.units,RowSigns.unit,hf,Units.smul_def]
  rw [hs,compactRowCoordinateRoots_signed]

private theorem coordinate_root_real {E I V : Type} [AddCommGroup V] [Module ℂ V]
    (e : I → Dual ℂ V) (T : V) (h : ∀ i, (e i T).im = 0)
    {α : Dual ℂ V} (hα : α ∈ compactRowCoordinateRoots E e) :
    (α T).im = 0 := by
  rcases hα.2 with ⟨_,i,rfl|rfl⟩ | ⟨i,j,_,rfl|rfl|rfl⟩ <;> simp [h]



variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀}
  {Q : ProperThetaStableParabolic P B} {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "𝔤" => ℂ ⊗[ℝ] g₀



theorem compact_row_coarsening {I E : Type} [Fintype I] [DecidableEq I]
    (e : Basis I ℂ (Dual ℂ D.h)) (hr : Set.range C.root = compactRowCoordinateRoots E e)
    (f : ℝ → ℝ) (hm : Monotone f) (ho : ∀ x, f (-x) = -f x)
    (hz : ∃ i, f (e i C.compactGrading).re ≠ 0) :
    ∃ y : C.Weight, C.Dominant (fun _ ↦ True) y ∧ y ≠ 0 ∧
      (∀ i, (e i (C.projectedParameterCompactGrading y)).re = f (e i C.compactGrading).re) ∧
      ∀ α : Q.C.h.root, 0 ≤ (C.root α C.compactGrading).re →
        0 ≤ (C.root α (C.projectedParameterCompactGrading y)).re := by
  let z : I → ℂ := fun i ↦ (f (e i C.compactGrading).re : ℂ)
  let T := (planeAxes e).equivFun.symm z
  have he (i : I) : e i T = (f (e i C.compactGrading).re : ℂ) :=
    (planeAxes_repr e T i).symm.trans (congrFun ((planeAxes e).equivFun.apply_symm_apply z) i)
  have hor (i : I) : (e i T).re = f (e i C.compactGrading).re :=
    (congrArg Complex.re (he i)).trans rfl
  have hn : T ≠ 0 := by
    obtain ⟨i,hi⟩ := hz
    intro h
    exact hi ((hor i).symm.trans (by rw [h,map_zero,Complex.zero_re]))
  have hreal (α : Q.C.h.root) : (C.root α T).im = 0 :=
    coordinate_root_real e T (fun i ↦ (congrArg Complex.im (he i)).trans rfl)
      (hr.le (Set.mem_range_self α))
  have hs (α : Q.C.h.root) : 0 ≤ (C.root α C.compactGrading).re → 0 ≤ (C.root α T).re :=
    coarsen_root_sign e (U := C.compactGrading) (V := T) hm ho hor (hr.le (Set.mem_range_self α))
  obtain ⟨y,hy,hy₀,hyT⟩ := C.compact_coarsening T hn hreal hs
  exact ⟨y,hy,hy₀,by rw [hyT]; exact hor,by rw [hyT]; exact hs⟩

end ClassicalFPP.SectionSix
