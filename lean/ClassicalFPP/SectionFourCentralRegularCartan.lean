import ClassicalFPP.SectionFourCentralOriginalCartanGeometry
import ClassicalFPP.FiniteFunctionalRegularEvaluation

/-! A Cartan direction separating every root, including the zero weight. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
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

local notation "G" => centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
private local instance : (G).cartan.IsCartanSubalgebra := (G).isCartan

/-- One Cartan element separates all actual roots from one another and
from the zero weight. -/
theorem centralOriginal_exists_separatingCartan :
    ∃ H : (G).cartan,
      (∀ β : (G).cartan.root, β.1 H ≠ 0) ∧
      ∀ β γ : (G).cartan.root, β ≠ γ → β.1 H ≠ γ.1 H := by
  let f : Option (G).cartan.root → Module.Dual ℂ (G).cartan
    | none => 0
    | some β => β.1.toLinear
  have hf : Function.Injective f := by
    intro a b hab
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some β =>
        exfalso
        obtain ⟨H, hH⟩ : ∃ H : (G).cartan, β.1 H ≠ 0 :=
          Function.ne_iff.mp ((G).cartan.isNonZero_coe_root β)
        exact hH (by
          have he := congrArg (fun p : Module.Dual ℂ (G).cartan => p H) hab
          simpa only [f, LinearMap.zero_apply, LieModule.Weight.toLinear_apply] using he.symm)
    | some α =>
      cases b with
      | none =>
        exfalso
        obtain ⟨H, hH⟩ : ∃ H : (G).cartan, α.1 H ≠ 0 :=
          Function.ne_iff.mp ((G).cartan.isNonZero_coe_root α)
        exact hH (by
          have he := congrArg (fun p : Module.Dual ℂ (G).cartan => p H) hab
          simpa only [f, LinearMap.zero_apply, LieModule.Weight.toLinear_apply] using he)
      | some β =>
        congr 1
        apply Subtype.ext
        apply LieModule.Weight.ext
        intro H
        simpa only [f, LieModule.Weight.toLinear_apply] using
          congrArg (fun p : Module.Dual ℂ (G).cartan => p H) hab
  obtain ⟨H, hH⟩ := exists_injective_evaluation_of_injective f hf
  refine ⟨H, ?_, ?_⟩
  · intro β hzero
    have he : f (some β) H = f none H := by simp [f, hzero]
    exact Option.some_ne_none β (hH he)
  · intro β γ hne he
    apply hne
    have hs : (some β : Option (G).cartan.root) = some γ :=
      hH (by simpa only [f, LieModule.Weight.toLinear_apply] using he)
    cases hs
    rfl

end ClassicalFPP.SectionFour
