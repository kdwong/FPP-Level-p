import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalConstant

/-! Strict positivity on the standard nilradical, with the type D endpoint treated separately. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 150000

namespace ClassicalFPP.SectionSeven.SignedOrder
open SectionSix
variable {c d : ℕ} {x : Fin c → ℝ} {I : Finset (Fin c)} {a : Grade c}


/-- Equality of the open faces of the two parameters for the restricted
roots eᵢ-eⱼ and eᵢ+eⱼ (i ≠ j), and also eᵢ when the rows have unequal sizes. -/
structure FixedRoots (d : ℕ) (y z : Fin c → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ z i
  order : ∀ i j, z i ≤ z j ↔ y i ≤ y j
  sum : ∀ i j, i ≠ j → (z i + z j = 0 ↔ y i + y j = 0)
  short : 0 < d → ∀ i, z i = 0 ↔ y i = 0

theorem fixed_roots (h : LineMotion d x I) (t : Ray) :
    FixedRoots d (interiorParameter x I) (SignedOrder.line x I t) := by
  obtain ⟨ho,hs,hd⟩ := h.same_face t.property
  obtain ⟨hp,hq,hr⟩ := h.same_face (show (0:ℝ) ≤ 1 from zero_le_one)
  refine ⟨fun i ↦ ?_,fun i j ↦ (ho i j).trans (hp i j).symm,
    fun i j n ↦ (hs i j n).trans (hq i j n).symm,
    fun n i ↦ (hd n i).trans (hr n i).symm⟩
  exact add_nonneg (h.nonneg i) (by split; exact t.property; exact le_rfl)

theorem FixedRoots.strict {y z : Fin c → ℝ} (h : FixedRoots d y z) :
    (∀ i j, y i < y j → 0 < z j - z i) ∧
    (∀ i j, i ≠ j → 0 < y i + y j → 0 < z i + z j) ∧
    (0 < d → ∀ i, 0 < y i → 0 < z i) := by
  exact ⟨fun i j he ↦ sub_pos.mpr (lt_of_not_ge fun hm ↦ he.not_ge ((h.order j i).mp hm)),
    fun i j hij he ↦ (add_nonneg (h.nonneg i) (h.nonneg j)).lt_of_ne
      (fun hm ↦ he.ne' ((h.sum i j hij).mp hm.symm)),
    fun hd i he ↦ (h.nonneg i).lt_of_ne (fun hm ↦ he.ne' ((h.short hd i).mp hm.symm))⟩

#print axioms fixed_roots
#print axioms FixedRoots.strict
end ClassicalFPP.SectionSeven.SignedOrder
