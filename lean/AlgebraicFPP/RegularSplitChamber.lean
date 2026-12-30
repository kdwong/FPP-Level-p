import SharedGK.Modules.Basic
import AlgebraicFPP.SplitCartanOfCentralizer

/-! The chamber of a real split element with zero compact centralizer. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct Classical
namespace ClassicalFPP.OrdinaryGrading
open SectionSix OrdinaryInduction.SRV
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 940000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] (P : CartanPair A g) (H : ℂ ⊗[ℝ] g)

local notation "T" => elementCentralizer H

def regularSplitChamber (hr : complexificationConjugation g H = H)
    (hp : complexificationLieEquiv P.theta H = -H)
    (hz : ∀ Y : P.k, ⁅H,Y.val⁆ = 0 → Y.val = 0) :
    PositiveCartan (ℂ ⊗[ℝ] g) := by
  letI := split_centralizer_cartan P H hr hp hz
  let h : T := ⟨H,show ⁅H,H⁆ = 0 from lie_self H⟩
  refine { h := T, positiveElement := h, regular := ?_ }
  intro α hα
  obtain ⟨X,hX,hne⟩ := α.val.exists_ne_zero
  have he : ⁅H,X⁆ = α.val h • X := IsKilling.lie_eq_smul_of_mem_rootSpace hX h
  have hi := eigenvalues_real P H hr hp _ X hne he
  have ht : α.val h = 0 := Complex.ext hα hi
  rw [ht,zero_smul] at he
  have ha : α.val.IsZero := by
    funext Y
    have hcomm : ⁅Y.val,X⁆ = 0 :=
      congrArg Subtype.val (LieModule.IsTrivial.trivial Y (⟨X,he⟩ : T))
    apply smul_left_injective ℂ hne
    exact (IsKilling.lie_eq_smul_of_mem_rootSpace hX Y).symm.trans
      (hcomm.trans (zero_smul ℂ X).symm)
  exact (show ¬ α.val.IsZero by simpa [LieSubalgebra.root] using α.property) ha

end ClassicalFPP.OrdinaryGrading
