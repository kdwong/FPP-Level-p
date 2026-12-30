import SharedGK.Modules.Basic
import AlgebraicFPP.IntegrationByMinors
import AlgebraicFPP.LinearTriangularAction
import AlgebraicFPP.LinearColumnWeights

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV
namespace InvariantDifferentials

open LieAlgebra TauCeti.Comodule
attribute [local instance 100] LieRing.ofAssociativeRing

open SectionNine
set_option maxHeartbeats 680000

variable {L I : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L]
  [Fintype I] [DecidableEq I] {C : PositiveCartan L}

variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]

/-- The determinant of the initial subspace cut out by a simple root
realizes the corresponding fundamental weight. -/
theorem occursOn_linear_column (M : DiagonalRepresentation C I)
    (j : AlgebraicGroupLieAlgebra ℂ B →ₗ⁅ℂ⁆ L)
    (c : TauCeti.Comodule ℂ B (I → ℂ))
    (hd : letI := c
          ∀ D, (M.φ (j D)).toLin' = lieAction (I → ℂ) D)
    (α : C.rootBase.support) :
    OccursOn j C.h C.positiveElement (C.rootBase.toCoweightBasis.coord α) := by
  classical
  obtain ⟨i,l,_,hi⟩ := M.roots α.val
  let ι := {k : I // M.level i ≤ M.level k}
  let e : ι ↪ I := ⟨Subtype.val,Subtype.val_injective⟩
  let d := (lieEquivMatrix' (R := ℂ) (n := I)).symm.toLieHom.comp M.φ
  apply occursOn_of_minor j C.h C.positiveElement e d c hd M.φ (fun _ ↦ rfl)
  · intro T a ha b
    have hab : a ≠ e b := fun h ↦ ha ⟨b,h.symm⟩
    rw [M.diagonal T,Matrix.diagonal_apply_ne _ hab]
  · intro X a ha b
    have hia : ¬ M.level i ≤ M.level a := fun h ↦ ha ⟨⟨a,h⟩,rfl⟩
    exact M.strict_upper X a (e b) ((le_of_not_ge hia).trans b.property)
  · intro T
    rw [M.column_weight α hi,LinearMap.sum_apply]
    exact (Finset.sum_subtype (p := fun k ↦ M.level i ≤ M.level k)
      (Finset.univ.filter (fun k ↦ M.level i ≤ M.level k)) (fun k ↦ by simp)
      (fun k ↦ M.e k T)).symm
  · intro X b
    exact M.strict_upper X (e b) (e b) le_rfl

end InvariantDifferentials
end ABPTV
end ClassicalFPP
