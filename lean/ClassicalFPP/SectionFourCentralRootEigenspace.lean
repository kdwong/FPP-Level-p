import ClassicalFPP.SectionFourCentralRegularCartan
import Mathlib.Algebra.Lie.Weights.Cartan

/-! The actual root spaces are individual eigenspaces of a separating Cartan element. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
    (hpos : 0 < s) (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ
    (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "G" => centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
private local instance : (G).cartan.IsCartanSubalgebra := (G).isCartan

/-- If one Cartan element separates all roots and the zero weight, each
root space is exactly one adjoint eigenspace. -/
theorem centralOriginal_rootSpace_eq_ad_eigenspace
    (H : (G).cartan)
    (hzero : ∀ β : (G).cartan.root, β.1 H ≠ 0)
    (hsep : ∀ β γ : (G).cartan.root, β ≠ γ → β.1 H ≠ γ.1 H)
    (β : (G).cartan.root) :
    (rootSpace (G).cartan (β.1 : (G).cartan → ℂ)).toSubmodule =
      (LieAlgebra.ad ℂ g H.val).eigenspace (β.1 H) := by
  let W : Option (G).cartan.root → Submodule ℂ g
    | none => (rootSpace (G).cartan (0 : (G).cartan → ℂ)).toSubmodule
    | some α => (rootSpace (G).cartan (α.1 : (G).cartan → ℂ)).toSubmodule
  let v : Option (G).cartan.root → ℂ
    | none => 0
    | some α => α.1 H
  have hv : Function.Injective v := by
    intro a b hab
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some α =>
        exfalso
        exact hzero α (by simpa only [v] using hab.symm)
    | some α =>
      cases b with
      | none =>
        exfalso
        exact hzero α (by simpa only [v] using hab)
      | some γ =>
        by_contra hne
        exact hsep α γ (by simpa only [Option.some.injEq] using hne)
          (by simpa only [v] using hab)
  have htop : ⨆ i, W i = ⊤ := by
    apply top_unique
    have ht := congrArg LieSubmodule.toSubmodule
      (LieModule.iSup_genWeightSpace_eq_top' ℂ (G).cartan g)
    simp only [LieSubmodule.iSup_toSubmodule, LieSubmodule.top_toSubmodule] at ht
    rw [← ht]
    refine iSup_le fun α => ?_
    by_cases hα : α.IsNonZero
    · have hm : α ∈ (G).cartan.root := by
        simpa only [LieSubalgebra.root, Finset.mem_filter, Finset.mem_univ, true_and] using hα
      exact le_iSup W (some ⟨α, hm⟩)
    · have hz : α.IsZero := not_not.mp hα
      simpa only [hz.eq, W] using (le_iSup W none)
  have hle : W ≤ fun i => (LieAlgebra.ad ℂ g H.val).eigenspace (v i) := by
    intro i x hx
    apply Module.End.mem_eigenspace_iff.mpr
    cases i with
    | none =>
      change ⁅H.val, x⁆ = (0 : ℂ) • x
      exact IsKilling.lie_eq_smul_of_mem_rootSpace hx H
    | some α =>
      change ⁅H.val, x⁆ = α.1 H • x
      exact IsKilling.lie_eq_smul_of_mem_rootSpace hx H
  have heq := (((LieAlgebra.ad ℂ g H.val).eigenspaces_iSupIndep.comp hv).le_iff_eq_of_iSup_eq_top htop).mp hle
  exact congrFun heq (some β)

/-- A fixed choice of one Cartan element separating all actual roots. -/
noncomputable def centralOriginalSeparatingCartan : (G).cartan :=
  Classical.choose (centralOriginal_exists_separatingCartan s hs hpos μ hμ hlen hform)

theorem centralOriginalSeparatingCartan_rootSpace (β : (G).cartan.root) :
    (rootSpace (G).cartan (β.1 : (G).cartan → ℂ)).toSubmodule =
      (LieAlgebra.ad ℂ g
        (centralOriginalSeparatingCartan s hs hpos μ hμ hlen hform).val).eigenspace
        (β.1 (centralOriginalSeparatingCartan s hs hpos μ hμ hlen hform)) := by
  have h := Classical.choose_spec
    (centralOriginal_exists_separatingCartan s hs hpos μ hμ hlen hform)
  exact centralOriginal_rootSpace_eq_ad_eigenspace
    s hs hpos μ hμ hlen hform _ h.1 h.2 β

end ClassicalFPP.SectionFour
