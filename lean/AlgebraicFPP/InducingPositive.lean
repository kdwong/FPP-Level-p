import AlgebraicFPP.InducingInfinitesimal
import ClassicalFPP.PositiveGradingBorel

/-! The inducing functional vanishes on the positive radical of every contained Borel. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

open LieAlgebra InnerConjugacy RationalComodule
variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  [FiniteDimensional ℂ g] [IsKilling ℂ g]
  {P : GKCoordinates A g} {R : P.Presentation} {Y : HC.{0} R.pair}
  {G : CharacterCoefficient R Y} {M : Subgroup R.K} {q : LieSubalgebra ℂ g}
  {α : q → ℂ} {X : HC.{0} R.pair}
  (C : PositiveCartan g)
local notation "n₀" => positiveRootSubalgebra C.h C.positiveElement
local notation "d" => Y.obj.lieAction
local notation "H₀" => C.positiveElement.val

theorem CharacterCoefficient.InducingEvaluation.zero_positive
    (H : G.InducingEvaluation M q α X) (e : g ≃ₗ⁅ℂ⁆ g)
    (hh : ∀ T : C.h, e T.val ∈ q)
    (hn : ∀ Z : n₀, e Z.val ∈ q)
    (Z : n₀) : α ⟨e Z.val,hn Z⟩ = 0 := by
  let f : Module.Dual ℂ g :=
    { toFun := fun W ↦ G.value (d (e W) G.vector)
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
    have hvan : G.value (d ⁅S.val,B.val⁆ G.vector) = 0 := by
      rw [LieHom.map_lie,Ring.lie_def,LinearMap.sub_apply,Module.End.mul_apply,
        Module.End.mul_apply,map_sub,H.differential,H.differential,H.differential,H.differential]
      ring
    rw [hb,map_smul,LinearMap.smul_apply,map_smul,smul_eq_mul] at hvan
    have hne : z ≠ 0 := fun h ↦ (ne_of_gt hz) (by rw [h,Complex.zero_re])
    exact LinearMap.mem_ker.mpr ((mul_eq_zero.mp hvan).resolve_left hne)
  have hz : f Z.val = 0 := LinearMap.mem_ker.mp (hle
    (by rw [positiveAdjointSpace_eq]; exact Z.property))
  have hv := H.differential ⟨e Z.val,hn Z⟩ G.vector
  rw [G.normalized,mul_one] at hv
  exact hv.symm.trans hz

end ClassicalFPP.ABPTV
