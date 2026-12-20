import ClassicalFPP.SectionFourLeviPositiveTrace

/-! The full positive-root half-sum as an adjoint trace. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped BigOperators Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]

/-- The trace on a sum of full root spaces is the sum of their evaluations
at the element defining the adjoint action. -/
theorem rootSum_trace_eq_sum
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (S : Finset h.root)
    (V : Submodule ℂ g)
    (hV : V = ⨆ α ∈ S, (rootSpace h (α.1 : h → ℂ)).toSubmodule)
    (H : h) (A : Module.End ℂ V) (hA : ∀ x : V, (A x : g) = ⁅H.val, (x : g)⁆) :
    LinearMap.trace ℂ V A = ∑ α ∈ S, α.1 H := by
  let R := fun α : h.root ↦ (rootSpace h (α.1 : h → ℂ)).toSubmodule
  let f : Module.End ℂ g := LieAlgebra.ad ℂ g H.val
  have hf (α : h.root) : Set.MapsTo f (R α) (R α) := by
    intro x hx
    rw [show f x = α.1 H • x from IsKilling.lie_eq_smul_of_mem_rootSpace hx H]
    exact (R α).smul_mem _ hx
  have hN : Set.MapsTo f V V := by
    intro x hx
    change ⁅H.val, x⁆ ∈ V
    exact (hA ⟨x, hx⟩) ▸ (A ⟨x, hx⟩).property
  have he : f.restrict hN = A := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (hA x).symm
  have hind : iSupIndep (fun α : S ↦ R α.val) :=
    (LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace' ℂ h g)).comp
      (Subtype.val_injective.comp Subtype.val_injective)
  have ht (α : h.root) : LinearMap.trace ℂ (R α) (f.restrict (hf α)) = α.1 H := by
    have hd : f.restrict (hf α) = (α.1 H) • LinearMap.id := by
      ext x
      exact IsKilling.lie_eq_smul_of_mem_rootSpace x.property H
    have hdim : Module.finrank ℂ (R α) = 1 :=
      IsKilling.finrank_rootSpace_eq_one α.val (LieSubalgebra.isNonZero_coe_root α)
    rw [hd, map_smul, LinearMap.trace_id, hdim]
    simp
  rw [← he]
  exact (LinearMap.trace_eq_sum_trace_restrict_of_eq_biSup («N» := R) S hind hf V hV hN).trans
    (Finset.sum_congr rfl (fun α _ ↦ ht α))

section Grading

variable (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (Y : h)
local notation "N" => positiveRootSubalgebra h Y
local notation "Rα" => fun α : h.root ↦ (rootSpace h (α.1 : h → ℂ)).toSubmodule
local notation "S" => Finset.univ.filter (fun α : h.root ↦ 0 < (α.1 Y).re)

omit [IsKilling ℂ g] in
private theorem positive_iSup : (N).toSubmodule = ⨆ α ∈ S, Rα α := by
  apply le_antisymm
  · change (⨆ χ : Module.Dual ℂ h, ⨆ (_ : 0 < (χ Y).re),
        rootSpace h (χ : h → ℂ)).toSubmodule ≤ _
    simp only [LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun χ ↦ iSup_le fun hp ↦ ?_
    by_cases hz : rootSpace h (χ : h → ℂ) = ⊥
    · simp only [hz, LieSubmodule.bot_toSubmodule, bot_le]
    let w : Weight ℂ h g := ⟨χ, hz⟩
    have hn : w.IsNonZero := by
      intro h
      have he := congrFun h Y
      change χ Y = 0 at he
      rw [he, Complex.zero_re] at hp
      exact (lt_irrefl _ hp)
    let α : h.root := ⟨w, by simpa [LieSubalgebra.root] using hn⟩
    exact le_iSup_of_le α (le_iSup_of_le (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩) le_rfl)
  · refine iSup_le fun α ↦ iSup_le fun hα ↦ ?_
    have hp := (Finset.mem_filter.mp hα).2
    change (rootSpace h (α.1 : h → ℂ)).toSubmodule ≤
      (⨆ χ : Module.Dual ℂ h, ⨆ (_ : 0 < (χ Y).re),
        rootSpace h (χ : h → ℂ)).toSubmodule
    rw [LieSubmodule.iSup_toSubmodule]
    exact le_iSup_of_le α.1.toLinear
      (by rw [LieSubmodule.iSup_toSubmodule]; exact le_iSup_of_le hp le_rfl)

/-- The trace of the Cartan adjoint action on the strictly positive root
subalgebra, for a grading that may vanish on some roots. -/
theorem positiveRoot_trace_eq_sum (H : h) (A : Module.End ℂ (N))
    (hA : ∀ x : N, (A x : g) = ⁅H.val, (x : g)⁆) :
    LinearMap.trace ℂ (N) A = ∑ α ∈ S, α.1 H := by
  exact rootSum_trace_eq_sum h S (N).toSubmodule (positive_iSup h Y) H A hA

end Grading

/-- The positive-root half-sum evaluates as half the trace of the
actual Cartan adjoint action on the positive root subalgebra. -/
theorem positiveRoot_half_trace (C : PositiveCartan g) (H : C.h)
    (A : Module.End ℂ (positiveRootSubalgebra C.h C.positiveElement))
    (hA : ∀ x, (A x : g) = ⁅H.val, (x : g)⁆) :
    C.rho H = (1 / 2 : ℂ) * LinearMap.trace ℂ _ A := by
  rw [positiveRoot_trace_eq_sum C.h C.positiveElement H A hA]
  unfold PositiveCartan.rho
  rw [LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
  rfl

end ClassicalFPP.SectionFour
