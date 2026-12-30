import SharedGK.Modules.Basic
import AlgebraicFPP.CompactHighestIntegral
import ClassicalFPP.SectionSevenRowCoroot

/-! The square of a Cartan plane bounds the absolute value of every
weight on each compact coroot by one. Applied to a highest weight this
forces all strictly raising operators to vanish. -/

noncomputable section
open Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.Axes
attribute [local instance 100] LieRing.ofAssociativeRing

variable {I H W : Type} [Fintype I] [DecidableEq I] [AddCommGroup H] [Module ℂ H]
  [AddCommGroup W] [Module ℂ W]

theorem equal_of_dual_basis (e : Basis I ℂ (Dual ℂ H)) {y z : H}
    (h : ∀ i, e i y = e i z) : y = z := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  have he : Module.Dual.eval ℂ H y = Module.Dual.eval ℂ H z := e.ext h
  rw [map_sub,sub_eq_zero]
  exact LinearMap.congr_fun he l

theorem half_row_bound (e : Basis I ℂ (Dual ℂ H)) (t : I → H)
    (ht : ∀ i j, e j (t i) = if i = j then 1 else 0)
    {χ : Dual ℂ H} (hc : ∀ i, χ (t i) = 1/2 ∨ χ (t i) = -(1/2))
    {n ε : ℕ} {r : Fin n → I} {Y : H} (hr : RowCoroot e r ε Y) :
    (χ Y).re ≤ 1 := by
  have h (i : I) : -(1/2) ≤ (χ (t i)).re ∧ (χ (t i)).re ≤ 1/2 := by
    rcases hc i with he | he <;> rw [he] <;> norm_num
  rcases hr with ⟨_,i,hi⟩ | ⟨i,j,_,hj | hj⟩
  · have he : Y = t (r i) + t (r i) := by
      apply equal_of_dual_basis e
      intro k
      rw [hi,map_add,ht]
      split_ifs <;> norm_num
    rw [he,map_add,Complex.add_re]
    linarith [(h (r i)).2]
  · have he : Y = t (r i) - t (r j) := by
      apply equal_of_dual_basis e
      intro k
      rw [hj,map_sub,ht,ht]
    rw [he,map_sub,Complex.sub_re]
    linarith [(h (r i)).2,(h (r j)).1]
  · have he : Y = t (r i) + t (r j) := by
      apply equal_of_dual_basis e
      intro k
      rw [hj,map_add,ht,ht]
    rw [he,map_add,Complex.add_re]
    linarith [(h (r i)).2,(h (r j)).2]

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} {D : CompactWeightData P}

theorem highest_of_plane_squares {a b ε δ : ℕ} (hD : D.HasKillingNorm)
    (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h)) (t : Fin a ⊕ Fin b → D.h)
    (ht : ∀ i j, e j (t i) = if i = j then 1 else 0)
    (hr : ∀ γ : D.h.root, 0 < (γ.1 D.positiveElement).re →
      RowCoroot e Sum.inl ε (D.coroot γ) ∨ RowCoroot e Sum.inr δ (D.coroot γ))
    {μ : CompactType A} {χ : Dual ℂ D.h} (hμ : D.IsHighestWeight μ χ)
    (ρ : P.k →ₗ⁅ℂ⁆ End ℂ W)
    (hs : ∀ i w, ρ (t i).val (ρ (t i).val w) = (1/4 : ℂ) • w)
    {w : W} (hw : ∀ y : D.h, ρ y.val w = χ y • w) :
    ∀ y : positiveRootSubalgebra D.h D.positiveElement, ρ y.val w = 0 := by
  let T : P.k →ₗ[ℂ] W :=
    { toFun := fun X ↦ ρ X w
      map_add' := fun X Y ↦ by rw [map_add,LinearMap.add_apply]
      map_smul' := fun z X ↦ by rw [map_smul,LinearMap.smul_apply] <;> rfl }
  suffices h : (positiveRootSubalgebra D.h D.positiveElement).toSubmodule ≤
      LinearMap.ker T from fun y ↦ h y.property
  change (⨆ α : Dual ℂ D.h, ⨆ (_ : 0 < (α D.positiveElement).re),
    rootSpace D.h (α : D.h → ℂ)).toSubmodule ≤ _
  rw [LieSubmodule.iSup_toSubmodule]
  refine iSup_le fun α ↦ ?_
  rw [LieSubmodule.iSup_toSubmodule]
  refine iSup_le fun ha X hX ↦ ?_
  change ρ X w = 0
  by_contra hne
  have hX₀ : X ≠ 0 := fun h ↦ hne (by rw [h,map_zero,LinearMap.zero_apply])
  change X ∈ rootSpace D.h (α : D.h → ℂ) at hX
  have hα : rootSpace D.h (α : D.h → ℂ) ≠ ⊥ :=
    fun h ↦ hX₀ (by rw [h] at hX; exact hX)
  let α₀ : LieModule.Weight ℂ D.h P.k := ⟨α,hα⟩
  have hα₀ : α₀.IsNonZero := by
    intro h
    have he : α D.positiveElement = 0 := congrFun h D.positiveElement
    exact (ne_of_gt ha) (by rw [he]; rfl)
  let γ : D.h.root := ⟨α₀,by simpa [LieSubalgebra.root] using hα₀⟩
  have he (y : D.h) : ρ y.val (ρ X w) = (χ+α) y • ρ X w := by
    have hh := congrArg (fun y ↦ ρ y w) (D.compact_root_action hD α hX y)
    rw [LieHom.map_lie,Ring.lie_def,LinearMap.sub_apply,End.mul_apply,End.mul_apply,hw,
      map_smul,map_smul,LinearMap.smul_apply] at hh
    rw [LinearMap.add_apply,add_smul]
    exact (sub_eq_iff_eq_add.mp hh).trans (add_comm _ _)
  have hb (i) : (χ+α) (t i) = 1/2 ∨ (χ+α) (t i) = -(1/2) := by
    have h := hs i (ρ X w)
    rw [he,map_smul,he,smul_smul] at h
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [sq,smul_left_injective ℂ hne h]
    norm_num
  have hu : ((χ+α) (D.coroot γ)).re ≤ 1 :=
    (hr γ ha).elim (half_row_bound e t ht hb) (half_row_bound e t ht hb)
  obtain ⟨m,hm⟩ := hμ.coroot_nat hD γ ha
  have hγ : α (D.coroot γ) = 2 := D.coroot_normalized γ
  rw [LinearMap.add_apply,hm,hγ,Complex.add_re] at hu
  norm_num at hu
  linarith [Nat.cast_nonneg (α := ℝ) m]

end ClassicalFPP.SectionSeven.Axes
