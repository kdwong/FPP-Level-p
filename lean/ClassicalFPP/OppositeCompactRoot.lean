import ClassicalFPP.RationalFirstLevel

/-! Opposite compact roots and preservation of a choice of positive roots. -/

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct

set_option maxHeartbeats 500000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}

theorem negative_compactRootSpace_ne_bot (α : D.h.root) :
    rootSpace D.h (fun H ↦ -α.1 H) ≠ ⊥ := by
  intro he
  obtain ⟨x, y, hxy⟩ := D.coroot_bracket α
  have hy : (y : P.k) = 0 := by
    have hm : (y : P.k) ∈ (⊥ : LieSubmodule ℂ D.h P.k) :=
      (congrArg (fun S : LieSubmodule ℂ D.h P.k ↦ (y : P.k) ∈ S) he).mp y.property
    exact hm
  have hc : (D.coroot α : P.k) = 0 := by
    rw [← hxy, hy, lie_zero]
  have hcz : D.coroot α = 0 := Subtype.ext hc
  have hnorm := D.coroot_normalized α
  rw [hcz] at hnorm
  have hz : α.1 (0 : D.h) = 0 := by
    simpa only [LieModule.Weight.toLinear_apply] using α.1.toLinear.map_zero
  rw [hz] at hnorm
  norm_num at hnorm

/-- The negative of a compact root is a compact root. -/
theorem exists_opposite_compactRoot (α : D.h.root) :
    ∃ β : D.h.root, β.1.toLinear = -α.1.toLinear := by
  let a : Module.Dual ℂ D.h := -α.1.toLinear
  have ha : rootSpace D.h (a : D.h → ℂ) ≠ ⊥ := negative_compactRootSpace_ne_bot α
  let w : LieModule.Weight ℂ D.h P.k := ⟨a, ha⟩
  have hw : w.IsNonZero := by
    intro h
    have hz := congrFun h (D.coroot α)
    change -(α.1 (D.coroot α)) = 0 at hz
    rw [D.coroot_normalized α] at hz
    norm_num at hz
  let β : D.h.root := ⟨w, by simpa [LieSubalgebra.root] using hw⟩
  exact ⟨β, rfl⟩


theorem same_positive_compactRoots (H : D.h)
    (h : ∀ a : D.h.root, 0 < (a.val D.positiveElement).re → 0 < (a.val H).re)
    (a : D.h.root) : 0 < (a.val H).re ↔ 0 < (a.val D.positiveElement).re := by
  refine ⟨fun ha ↦ ?_,h a⟩
  rcases (D.regular a).lt_or_gt with hn | hp
  · obtain ⟨b,hb⟩ := exists_opposite_compactRoot a
    have he (X : D.h) : (b.val X).re = -(a.val X).re := by
      change ((b.val.toLinear : Module.Dual ℂ D.h) X).re = _
      rw [hb,LinearMap.neg_apply,Complex.neg_re]
      rfl
    have hp := h b (by rw [he]; exact neg_pos.mpr hn)
    rw [he] at hp
    linarith
  · exact hp

end ClassicalFPP.BottomLayerCartan
