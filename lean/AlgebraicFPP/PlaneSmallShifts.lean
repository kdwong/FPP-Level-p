import SharedGK.Modules.Basic
import ClassicalFPP.CartanGradingEigenspaces
import ClassicalFPP.OrdinaryElementCentralizer

/-! Joint rotation weights of the Levi algebra. -/
noncomputable section
open Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 360000

namespace ClassicalFPP.SectionSeven.PlaneRotation

open OrdinaryInduction
variable {r : ℕ} {m : Type} [LieRing m] [LieAlgebra ℂ m]

def SmallShifts (k : Fin r → m) : Prop :=
  ∀ U : Submodule ℂ m, (∀ X : m, X ≠ 0 → ∀ w : Fin r → ℂ,
      (∀ i, w i = 0 ∨ w i = 4 ∨ w i = -4) → (∀ i, ⁅k i,X⁆ = w i • X) → X ∈ U) → U = ⊤

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [IsKilling ℂ g] (S : g) (k : Fin r → SRV.elementCentralizer S)

theorem small_shifts_of_cartan (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]
    (hh : S ∈ h) (hk : ∀ i, (k i).val ∈ h)
    (hw : ∀ i, ∀ X : g, X ≠ 0 → ⁅S,X⁆ = 0 → ∀ w : ℂ,
      ⁅(k i).val,X⁆ = w • X → w = 0 ∨ w = 4 ∨ w = -4) : SmallShifts k := by
  intro U hU
  let M := SRV.elementCentralizer S
  have hle : (ad ℂ g S).eigenspace 0 ≤ U.map M.toSubmodule.subtype := by
    rw [cartanGrading_eigenspace_eq_rootSum h ⟨S,hh⟩]
    refine iSup_le fun a X hX ↦ ?_
    have hm : ⁅S,X⁆ = 0 := by
      have he := IsKilling.lie_eq_smul_of_mem_rootSpace hX (⟨S,hh⟩ : h)
      rw [a.property,zero_smul] at he
      exact he
    by_cases hz : X = 0
    · rw [hz]; exact Submodule.zero_mem _
    let y : M := ⟨X,hm⟩
    let w (i : Fin r) := a.val ⟨(k i).val,hk i⟩
    have he (i) : ⁅(k i).val,X⁆ = w i • X :=
      IsKilling.lie_eq_smul_of_mem_rootSpace hX (⟨(k i).val,hk i⟩ : h)
    exact ⟨y,hU y (fun h ↦ hz (congrArg Subtype.val h)) w
      (fun i ↦ hw i X hz hm _ (he i)) (fun i ↦ Subtype.ext (he i)),rfl⟩
  apply top_unique
  intro x _
  have hx : x.val ∈ (ad ℂ g S).eigenspace 0 :=
    Module.End.mem_eigenspace_iff.mpr ((show ⁅S,x.val⁆ = 0 from x.property).trans
      (zero_smul ℂ x.val).symm)
  obtain ⟨y,hy,he⟩ := hle hx
  exact (show y = x from Subtype.ext he) ▸ hy

#print axioms small_shifts_of_cartan
end ClassicalFPP.SectionSeven.PlaneRotation
