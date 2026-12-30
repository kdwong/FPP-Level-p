import ClassicalFPP.SectionTenProductCoroots
import ClassicalFPP.RootGradedLeviRootSpaces
import ClassicalFPP.RootGradedLeviProjection

/-! Root spaces of a prescribed real grade under a product decomposition. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionTen.ProductSystem

variable {L M N : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L]
  [LieRing M] [LieAlgebra ℂ M] [FiniteDimensional ℂ M] [IsKilling ℂ M]
  [LieRing N] [LieAlgebra ℂ N] [FiniteDimensional ℂ N] [IsKilling ℂ N]
  (E : N ≃ₗ⁅ℂ⁆ (L × M)) (C : PositiveCartan L) (D : PositiveCartan M)


section
variable {U : Type*} [LieRing U] [LieAlgebra ℂ U]
  (H : LieSubalgebra ℂ U) [LieRing.IsNilpotent H] (z : H) (p : ℝ → Prop)

/-- Sum of the root spaces whose real grades satisfy $p$, including
the zero weight precisely when $p(0)$ holds. -/
def graded : Submodule ℂ U :=
  ⨆ μ : Module.Dual ℂ H, ⨆ (_ : p (μ z).re), (rootSpace H μ).toSubmodule

theorem graded_mem {μ : Module.Dual ℂ H} (h : p (μ z).re) {x : U} (hx : x ∈ rootSpace H μ) :
    x ∈ graded H z p := by
  have incl : (rootSpace H μ).toSubmodule ≤ graded H z p :=
    le_iSup_of_le μ (le_iSup_of_le h le_rfl)
  exact incl hx

theorem graded_parabolic :
    (nonnegativeRootSubalgebra H z).toSubmodule = graded H z (0 ≤ ·) := by
  simp only [nonnegativeRootSubalgebra,LieSubmodule.iSup_toSubmodule,graded]

theorem graded_radical :
    (positiveRootSubalgebra H z).toSubmodule = graded H z (0 < ·) := by
  simp only [positiveRootSubalgebra,LieSubmodule.iSup_toSubmodule,graded]

theorem graded_levi :
    (zeroRealRootSubalgebra H z).toSubmodule = graded H z (· = 0) :=
  zeroRealRootSubalgebra_toSubmodule H z

theorem graded_zero_bot (h : ¬ p 0) : graded H 0 p = ⊥ := by
  simp [graded,h]

theorem graded_zero_top [FiniteDimensional ℂ U] (h : p 0) : graded H 0 p = ⊤ := by
  have ht := congrArg LieSubmodule.toSubmodule (LieModule.iSup_genWeightSpace_eq_top' ℂ H U)
  rw [LieSubmodule.top_toSubmodule,LieSubmodule.iSup_toSubmodule] at ht
  apply top_unique
  rw [← ht]
  refine iSup_le fun α ↦ ?_
  have ha : p (α (0 : H)).re := by simpa using h
  exact le_iSup_of_le α.toLinear (le_iSup_of_le ha le_rfl)
end

/-- The grading element corresponding to the given pair of elements. -/
def grading (z : C.h) (w : D.h) : cartan E C D := (split E C D).symm (z,w)

omit [FiniteDimensional ℂ N] [IsKilling ℂ N] in
theorem grading_val (z : C.h) (w : D.h) :
    E (grading E C D z w).val = (z.val,w.val) := by
  rw [split_val,grading,LieEquiv.apply_symm_apply]

omit [FiniteDimensional ℂ N] [IsKilling ℂ N] in
theorem evaluate (μ : Module.Dual ℂ C.h) (ν : Module.Dual ℂ D.h) (z : C.h) (w : D.h) :
    join E C D (μ,ν) (grading E C D z w) = μ z + ν w := by
  rw [join_apply,grading,LieEquiv.apply_symm_apply]

/-- Decomposition of a sum of graded root spaces for an arbitrary set
of real grades. The two grading elements need not be regular. -/
theorem graded_iff (z : C.h) (w : D.h) (p : ℝ → Prop) (x : N) :
    x ∈ graded (cartan E C D) (grading E C D z w) p ↔
    (E x).1 ∈ graded C.h z p ∧ (E x).2 ∈ graded D.h w p := by
  let S := graded (cartan E C D) (grading E C D z w) p
  let R := graded C.h z p
  let T := graded D.h w p
  have fwd : S ≤ (R.prod T).comap E.toLinearEquiv.toLinearMap := by
    refine iSup_le fun μ ↦ iSup_le fun hm ↦ ?_
    obtain ⟨⟨α,β⟩,rfl⟩ := (join E C D).surjective μ
    rw [evaluate] at hm
    intro y hy
    obtain ⟨⟨h₁,hz⟩,⟨h₂,hw⟩⟩ :=
      (rootspace_split_iff _ C.h D.h E (split E C D) (split_val E C D) α β y).mp hy
    change (E y).1 ∈ R ∧ (E y).2 ∈ T
    constructor
    · by_cases h : β = 0
      · exact graded_mem C.h z p (μ := α) (by simpa only [h,LinearMap.zero_apply,add_zero] using hm) h₁
      rw [hz h]
      exact R.zero_mem
    by_cases h : α = 0
    · exact graded_mem D.h w p (μ := β) (by simpa only [h,LinearMap.zero_apply,zero_add] using hm) h₂
    rw [hw h]
    exact T.zero_mem
  refine ⟨fun h ↦ fwd h,?_⟩
  have h₁ : R ≤ S.comap (firstInclusion E).toLinearMap := by
    refine iSup_le fun μ ↦ iSup_le fun hm ↦ ?_
    intro y hy
    exact graded_mem _ _ p (μ := join E C D (μ,0)) (by rw [evaluate,LinearMap.zero_apply,add_zero]; exact hm)
      (first_root_mem E C D μ hy)
  have h₂ : T ≤ S.comap (secondInclusion E).toLinearMap := by
    refine iSup_le fun μ ↦ iSup_le fun hm ↦ ?_
    intro y hy
    exact graded_mem _ _ p (μ := join E C D (0,μ)) (by rw [evaluate,LinearMap.zero_apply,zero_add]; exact hm)
      (second_root_mem E C D μ hy)
  rintro ⟨ha,hb⟩
  have e : firstInclusion E (E x).1 + secondInclusion E (E x).2 = x := by
    apply E.injective
    rw [map_add]
    change E (E.symm ((E x).1,0)) + E (E.symm (0,(E x).2)) = _
    rw [LieEquiv.apply_symm_apply,LieEquiv.apply_symm_apply]
    simp
  exact e ▸ S.add_mem (show firstInclusion E (E x).1 ∈ S from h₁ ha)
    (show secondInclusion E (E x).2 ∈ S from h₂ hb)

end ClassicalFPP.SectionTen.ProductSystem
