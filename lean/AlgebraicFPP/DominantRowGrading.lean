import AlgebraicFPP.CompactRowCoarsening
import AlgebraicFPP.GradedCartan
import ClassicalFPP.RealWeightCoordinates

/-! Realization of a nonzero dominant row by the actual grading element. -/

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

open private coordinate_root_real from AlgebraicFPP.CompactRowCoarsening

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P} (C : BottomLayerCartan D Q)


/-- The metric and coordinate functionals need only have the same
sign on the restricted roots. This includes the reducible root system
of type D in rank two. -/
theorem compact_row_grading {I E : Type} [Fintype I] [DecidableEq I]
    (e : Basis I ℂ (Dual ℂ D.h)) (hr : Set.range C.root = compactRowCoordinateRoots E e)
    (c : I → ℝ) (hz : ∃ i, c i ≠ 0)
    (hd : C.Dominant (fun _ ↦ True) (realCoordinateWeightMap e c))
    (hs : ∀ T : D.h, (∀ i, (e i T).re = c i) → ∀ x : Q.C.h.root,
      0 ≤ D.weightForm (realCoordinateWeightMap e c) (C.root x) → 0 ≤ (C.root x T).re) :
    ∃ (y : C.Weight) (hy : C.Dominant (fun _ ↦ True) y) (hny : y ≠ 0),
      ∀ i, (e i (C.atWeight y hy hny).compactGrading).re = c i := by
  have ha : realCoordinateWeightMap e c ≠ 0 := by
    obtain ⟨i,hi⟩ := hz
    intro h
    have hx := realCoordinateWeightMap_coefficients e c i
    rw [h,map_zero,Finsupp.zero_apply] at hx
    exact hi (Complex.ofReal_injective (hx.symm.trans Complex.ofReal_zero.symm))
  let C' := C.atWeight (realCoordinateWeightMap e c) hd ha
  let z : I → ℂ := fun i ↦ (c i : ℂ)
  let T := (planeAxes e).equivFun.symm z
  have he (i : I) : e i T = (c i : ℂ) :=
    (planeAxes_repr e T i).symm.trans (congrFun ((planeAxes e).equivFun.apply_symm_apply z) i)
  have hor (i : I) : (e i T).re = c i := (congrArg Complex.re (he i)).trans rfl
  have hn : T ≠ 0 := by
    obtain ⟨i,hi⟩ := hz
    intro h
    exact hi ((hor i).symm.trans (by rw [h,map_zero,Complex.zero_re]))
  have hreal (x : Q.C.h.root) : (C.root x T).im = 0 :=
    coordinate_root_real e T (fun i ↦ (congrArg Complex.im (he i)).trans rfl)
      (hr.le (Set.mem_range_self x))
  have hsign (x : Q.C.h.root) : 0 ≤ (C.root x C'.compactGrading).re → 0 ≤ (C.root x T).re := by
    intro hx
    apply hs T hor x
    change 0 ≤ (x.val (C.includeCompact (C.projectedParameterCompactGrading
      (realCoordinateWeightMap e c)))).re at hx
    rwa [C.projectedParameterCompactGrading_root,Complex.ofReal_re] at hx
  obtain ⟨y,hy,hy₀,hyT⟩ := C'.compact_coarsening T hn hreal hsign
  refine ⟨y,hy,hy₀,?_⟩
  change ∀ i, (e i (C'.projectedParameterCompactGrading y)).re = c i
  rw [hyT]
  exact hor

end ClassicalFPP.SectionSix
