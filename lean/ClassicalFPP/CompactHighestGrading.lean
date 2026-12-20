import ClassicalFPP.CompactParabolicDominance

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
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B}
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)

private theorem negative_compactRootSpace_ne_bot (α : D.h.root) :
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

/-- The original negative compact roots have nonpositive parabolic
grading, by the original opposite-root brackets and weak dominance. -/
theorem compactRoot_grading_nonpositive (α : D.h.root)
    (hα : (α.1 D.positiveElement).re < 0) : (α.1 C.compactGrading).re ≤ 0 := by
  let a : Module.Dual ℂ D.h := -α.1.toLinear
  have hspace : rootSpace D.h (a : D.h → ℂ) ≠ ⊥ := negative_compactRootSpace_ne_bot α
  have hane : a ≠ 0 := by
    intro he
    have hz := LinearMap.congr_fun he (D.coroot α)
    change -(α.1 (D.coroot α)) = 0 at hz
    rw [D.coroot_normalized α] at hz
    norm_num at hz
  let aw : LieModule.Weight ℂ D.h P.k := ⟨a, hspace⟩
  have hanz : aw.IsNonZero := fun he ↦ hane (DFunLike.coe_injective he)
  let β : D.h.root := ⟨aw, by simpa [LieSubalgebra.root] using hanz⟩
  have hp : 0 < (β.1 D.positiveElement).re := by
    change 0 < (a D.positiveElement).re
    simpa only [a, LinearMap.neg_apply, LieModule.Weight.toLinear_apply,
      Complex.neg_re] using neg_pos.mpr hα
  have hg := C.compactRoot_grading_nonnegative β hp
  change 0 ≤ (a C.compactGrading).re at hg
  simpa only [a, LinearMap.neg_apply, LieModule.Weight.toLinear_apply,
    Complex.neg_re, neg_nonneg] using hg

/-- For every original compact highest vector, the actual parabolic
grading is diagonalizable and its highest-vector eigenvalue is maximal.
No native coordinates or positive Hermitian reference form is assumed. -/
theorem compactType_grading_of_highestWeight
    (T : PairModule.{u} (P.compactLiePair C.ambientPoints)) (hT : T.IsIrreducible)
    (μ : C.Weight) (v : T.V) (hv : v ≠ 0)
    (hcart : ∀ H : D.h, T.action (H : P.k) v = μ H • v)
    (hpos : ∀ Y : positiveRootSubalgebra D.h D.positiveElement,
      T.action (Y : P.k) v = 0) :
    (⨆ z : ℂ, (T.action Q.compactGradingElement).eigenspace z) = ⊤ ∧
      (T.action Q.compactGradingElement).eigenspace (μ C.compactGrading) ≠ ⊥ ∧
      ∀ z : ℂ, (μ C.compactGrading).re < z.re →
        (T.action Q.compactGradingElement).eigenspace z = ⊥ := by
  letI := LieRingModule.compLieHom T.V T.action
  letI := LieModule.compLieHom T.V T.action
  letI := P.compactType_lieIrreducible_of_connected C.ambientPoints T C.ambientConnected hT
  let n₀ := positiveRootSubalgebra D.h (-D.positiveElement)
  let b₀ := nonnegativeRootSubalgebra D.h D.positiveElement
  let J := {a : D.h.root // (a.1 D.positiveElement).re < 0}
  let α : J → ℂ := fun a ↦ -(a.val.1 C.compactGrading)
  have hα (a : J) : 0 ≤ (α a).re := by
    simpa only [α, Complex.neg_re] using neg_nonneg.mpr
      (C.compactRoot_grading_nonpositive a.val a.property)
  have hG : Q.compactGradingElement = (C.compactGrading : P.k) := by
    apply Subtype.ext
    exact (congrArg Subtype.val C.grading_eq).symm.trans (C.include_eq C.compactGrading)
  have hn : n₀.toSubmodule ≤
      ⨆ a : J, Q.compactGradingAction.eigenspace (-α a) := by
    change (⨆ a : Module.Dual ℂ D.h, ⨆ (_ : 0 < (a (-D.positiveElement)).re),
      rootSpace D.h (a : D.h → ℂ)).toSubmodule ≤ _
    rw [LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun a ↦ ?_
    rw [LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun ha x hx ↦ ?_
    by_cases hzero : rootSpace D.h (a : D.h → ℂ) = ⊥
    · have hx0 : x = 0 := by
        have hm : x ∈ rootSpace D.h (a : D.h → ℂ) := hx
        rw [hzero] at hm
        exact hm
      exact hx0 ▸ Submodule.zero_mem _
    have hane : a ≠ 0 := by intro he; simpa [he] using ha
    let aw : LieModule.Weight ℂ D.h P.k := ⟨a, hzero⟩
    have hanz : aw.IsNonZero := fun he ↦ hane (DFunLike.coe_injective he)
    let β : D.h.root := ⟨aw, by simpa [LieSubalgebra.root] using hanz⟩
    let j : J := ⟨β, by
      change (a D.positiveElement).re < 0
      simpa only [map_neg, Complex.neg_re, neg_pos] using ha⟩
    apply Submodule.mem_iSup_of_mem j
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅Q.compactGradingElement, x⁆ = (-α j) • x
    rw [hG]
    have hj : -α j = a C.compactGrading := by
      simp only [α, j, β, aw, LieModule.Weight.coe_weight_mk,
        LieModule.Weight.toLinear_apply, neg_neg]
    exact (C.compactRootSpace_lie_eq_smul a hx C.compactGrading).trans
      (congrArg (fun c : ℂ ↦ c • x) hj.symm)
  have hreg (a : Module.Dual ℂ D.h) (ha : rootSpace D.h (a : D.h → ℂ) ≠ ⊥)
      (he : (a D.positiveElement).re = 0) : a = 0 := by
    by_contra hz
    let aw : LieModule.Weight ℂ D.h P.k := ⟨a, ha⟩
    have hanz : aw.IsNonZero := fun he ↦ hz (DFunLike.coe_injective he)
    exact D.regular ⟨aw, by simpa [LieSubalgebra.root] using hanz⟩ he
  have hb : ∀ Y ∈ b₀, ∃ c : ℂ, T.action Y v = c • v := by
    intro Y hY
    have hs := nonnegative_rootSubalgebra_eq_cartan_sup_positive D.h D.positiveElement hreg
    have hy : Y ∈ (nonnegativeRootSubalgebra D.h D.positiveElement).toSubmodule := hY
    obtain ⟨A, hA, B, hB, he⟩ := Submodule.mem_sup.mp (hs ▸ hy)
    refine ⟨μ ⟨A, hA⟩, ?_⟩
    rw [← he, map_add, LinearMap.add_apply, hpos ⟨B, hB⟩, add_zero]
    exact hcart ⟨A, hA⟩
  have hHv : T.action Q.compactGradingElement v = μ C.compactGrading • v :=
    (congrArg (fun X : P.k ↦ T.action X v) hG).trans (hcart C.compactGrading)
  have hs := negative_sup_nonnegative_rootSubalgebra_eq_top D.h D.positiveElement
  have hd := eigenspaces_eq_top_of_complementary_eigenvector n₀ b₀ hs
    Q.compactGradingElement α hn (μ C.compactGrading) v hv hHv hb
  have hm := maximalEigenspace_of_nonnegative_lowering_weights n₀ b₀ hs
    Q.compactGradingElement α hn (μ C.compactGrading) v hv hHv hb hα
  exact ⟨hd, hm.1, hm.2⟩

end ClassicalFPP.BottomLayerCartan
