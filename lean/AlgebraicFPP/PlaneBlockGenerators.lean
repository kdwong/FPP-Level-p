import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneEndMatrices
import AlgebraicFPP.PlaneRowGenerators

/-! The two compact blocks generate the entire action. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 490000

namespace ClassicalFPP.SectionSeven
open Axes SpinClifford
attribute [local instance 100] LieRing.ofAssociativeRing
variable {I J g V : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V]


open Axes.RealFrame

theorem TwoRows.of_skew_blocks (d : g →ₗ⁅ℂ⁆ End ℂ V)
    (F : g →ₗ⁅ℂ⁆ Matrix (I ⊕ J) (I ⊕ J) ℂ) (hf : Function.Injective F)
    (L : I → I → g) (R : J → J → g)
    (hl : ∀ i j, F (L i j) = skewUnit (.inl j) (.inl i))
    (hr : ∀ i j, F (R i j) = skewUnit (.inr j) (.inr i))
    (sk : ∀ z, (F z).transpose = - F z)
    (blk : ∀ z i j, Sum.elim (fun _ ↦ true) (fun _ ↦ false) i ≠
      Sum.elim (fun _ ↦ true) (fun _ ↦ false) j → F z i j = 0)
    (hs : letI : LieRingModule g V := LieRingModule.compLieHom V d
          letI : LieModule ℂ g V := LieModule.compLieHom V d
          LieModule.IsIrreducible ℂ g V) :
    TwoRows (operators d L) (operators d R) := by
  refine of_generators d L R ?_ ?_ hs
  · intro i j k m
    apply hf
    rw [map_zero,F.map_lie,hl,hr]
    simp [Ring.lie_def,skewUnit,mul_sub,sub_mul,matrix_unit_prod]
  let a := fun i : I × I ↦ L i.1 i.2
  let b := fun j : J × J ↦ R j.1 j.2
  have eq : Set.range (Sum.elim a b) = Set.range a ∪ Set.range b := by
    ext x
    constructor
    · rintro ⟨i|j,rfl⟩
      · exact .inl ⟨i,rfl⟩
      exact .inr ⟨j,rfl⟩
    rintro (⟨i,rfl⟩|⟨j,rfl⟩)
    · exact ⟨.inl i,rfl⟩
    exact ⟨.inr j,rfl⟩
  rw [←eq]
  refine span_of_skewUnits F.toLinearMap hf (Sum.elim (fun _ ↦ true) (fun _ ↦ false)) sk blk _ ?_
  rintro (i|i) (j|j) h _
  · exact ⟨.inl (j,i),hl _ _⟩
  · cases h
  · cases h
  exact ⟨.inr (j,i),hr _ _⟩

end ClassicalFPP.SectionSeven
