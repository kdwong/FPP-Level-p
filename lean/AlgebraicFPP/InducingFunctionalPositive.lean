import AlgebraicFPP.InducingInfinitesimal
import ClassicalFPP.PositiveGradingBorel

/-! Positive root vectors on a covariant functional of an arbitrary module. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

open LieAlgebra InnerConjugacy RationalComodule
variable {g V : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  [AddCommGroup V] [Module ℂ V] {q : LieSubalgebra ℂ g} {α : q → ℂ}
  (d : g →ₗ⁅ℂ⁆ Module.End ℂ V) (φ : Module.Dual ℂ V) (C : PositiveCartan g)
local notation "n₀" => positiveRootSubalgebra C.h C.positiveElement
local notation "H₀" => C.positiveElement.val

/-- A functional transforming by a character of a parabolic algebra
vanishes on every vector obtained by the action of a positive root
space in a Borel contained in that algebra. -/
theorem covariant_vanishes_on_positive
    (hdif : ∀ X : q, ∀ v, φ (d X.val v) = α X * φ v)
    (e : g ≃ₗ⁅ℂ⁆ g) (hh : ∀ T : C.h, e T.val ∈ q)
    (hn : ∀ Z : n₀, e Z.val ∈ q) (Z : n₀) (v : V) :
    φ (d (e Z.val) v) = 0 := by
  let f : Module.Dual ℂ g :=
    { toFun := fun W ↦ φ (d (e W) v)
      map_add' := by intros; rw [map_add,map_add,LinearMap.add_apply,map_add]
      map_smul' := by intros; rw [map_smul,map_smul,LinearMap.smul_apply,map_smul]; rfl }
  have hle : positiveAdjointSpace (H₀) ≤ f.ker := by
    refine iSup_le fun z ↦ iSup_le fun hz W hW ↦ ?_
    have hm : W ∈ n₀ := by
      change W ∈ (n₀).toSubmodule
      rw [← positiveAdjointSpace_eq]
      exact Submodule.mem_iSup_of_mem z (Submodule.mem_iSup_of_mem hz hW)
    let S : q := ⟨e (H₀),hh C.positiveElement⟩
    let B : q := ⟨e W,hn ⟨W,hm⟩⟩
    have hb : ⁅S.val,B.val⁆ = z • e W := by
      change ⁅e (H₀),e W⁆ = _
      rw [← LieEquiv.map_lie,show ⁅H₀,W⁆ = z • W from Module.End.mem_eigenspace_iff.mp hW,
        map_smul]
    have hvan : φ (d ⁅S.val,B.val⁆ v) = 0 := by
      rw [LieHom.map_lie,Ring.lie_def,LinearMap.sub_apply,Module.End.mul_apply,
        Module.End.mul_apply,map_sub,hdif,hdif,hdif,hdif]
      ring
    rw [hb,map_smul,LinearMap.smul_apply,map_smul,smul_eq_mul] at hvan
    have hne : z ≠ 0 := fun h ↦ (ne_of_gt hz) (by rw [h,Complex.zero_re])
    exact LinearMap.mem_ker.mpr ((mul_eq_zero.mp hvan).resolve_left hne)
  have hZ : Z.val ∈ positiveAdjointSpace (H₀) := by
    rw [positiveAdjointSpace_eq]
    exact Z.property
  exact LinearMap.mem_ker.mp (hle hZ)

end ABPTV

end ClassicalFPP
