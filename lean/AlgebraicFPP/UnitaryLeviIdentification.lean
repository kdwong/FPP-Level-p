import AlgebraicFPP.UnitaryBlockFibre

/-! The common parabolic and inducing Lie algebra for two split frames. -/
noncomputable section
open Langlands.HarishChandra CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

variable {B' D' : Type} [CommRing B'] [HopfAlgebra ℂ B'] [CommRing D'] [HopfAlgebra ℂ D']
  (Q' : C.BlockInductionCoordinates d B' D')

theorem parabolic_eq : Q.parabolic = Q'.parabolic := by
  ext x
  exact (Q.parabolic_entries x).trans (Q'.parabolic_entries x).symm

/-- The block Levi is independent of the split frame. -/
def identifyLevi : Q.levi ≃ₗ⁅ℂ⁆ Q'.levi where
  toFun x := ⟨x.val,(Q'.levi_entries _).mpr ((Q.levi_entries _).mp x.property)⟩
  invFun x := ⟨x.val,(Q.levi_entries _).mpr ((Q'.levi_entries _).mp x.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

theorem projection_eq (x : Q.parabolic) (y : Q'.parabolic) (h : x.val = y.val) :
    Q.identifyLevi Q' (Q.projection x) = Q'.projection y := by
  apply Subtype.ext
  apply (show Function.Injective C.lie from C.lie.injective)
  change C.lie (Q.projection x).val = C.lie (Q'.projection y).val
  ext i j
  rw [Q.projection_entries,Q'.projection_entries,h]

/-- The two normalizing traces agree on corresponding elements. -/
theorem normalizing_trace_eq (x : Q.parabolic) (y : Q'.parabolic) (h : x.val = y.val) :
    LinearMap.trace ℂ Q.radical (Q.radicalAction x) =
      LinearMap.trace ℂ Q'.radical (Q'.radicalAction y) := by
  let e : Q.radical ≃ₗ[ℂ] Q'.radical := {
    toFun z := ⟨z.val,(Q'.radical_entries _).mpr ((Q.radical_entries _).mp z.property)⟩
    invFun z := ⟨z.val,(Q.radical_entries _).mpr ((Q'.radical_entries _).mp z.property)⟩
    left_inv _ := rfl
    right_inv _ := rfl
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  rw [← LinearMap.trace_conj' _ e]
  apply congrArg (LinearMap.trace ℂ Q'.radical)
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  change (Q.radicalAction x (e.symm z)).val = (Q'.radicalAction y z).val
  rw [Q.radical_bracket,Q'.radical_bracket,h]
  rfl

/-- The labelled inclusions of each general linear summand agree. -/
theorem identified_inclusion (σ : d.SplitSlot ≃ (Fin p ⊕ Fin q))
    (hs : ∀ i, Sum.elim d.topBlock d.bottomBlock (σ i) = i.1)
    (k : Fin d.length) (X : Matrix
      (Fin ((d.block k).topSize + (d.block k).bottomSize))
      (Fin ((d.block k).topSize + (d.block k).bottomSize)) ℂ) :
    Q.identifyLevi Q' (Q.blockInclusion σ k hs X) = Q'.blockInclusion σ k hs X := by
  apply Subtype.ext
  apply (show Function.Injective C.lie from C.lie.injective)
  exact (Q.blockRealization.matrix_inclusion (blockAxes σ k hs) X).trans
    (Q'.blockRealization.matrix_inclusion (blockAxes σ k hs) X).symm

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
