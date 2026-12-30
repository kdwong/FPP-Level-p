import ClassicalFPP.PairedLevel

/-! The paired matrix units lift all endomorphisms of a labelled eigenspace. -/
noncomputable section
open Matrix Langlands.RealCoveringGroups
open scoped Classical TensorProduct
namespace ClassicalFPP.CompactFactor
set_option autoImplicit false
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 750000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {J : Type} [Fintype J] [DecidableEq J]
  {I : Type} [Fintype I] [DecidableEq I]
  {o : J → J} {s : Set J} {d : J → ℂ} {a : ℂ} {j : I → J}
local notation "L₀" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix o)

namespace PairedLevel
variable (E : PairedLevel o s d a j)
local notation "R" => orthogonalPairingRootVector o (PairedLevel.involutive E)

theorem locations (i k : I) (b c : J) (h : (R (j i) (j k)).val b c ≠ 0) :
    (b = j i ∧ c = j k) ∨ (b = o (j k) ∧ c = o (j i)) := by
  by_contra hn
  change (single (j i) (j k) (1 : ℂ) - single (o (j k)) (o (j i)) (1 : ℂ) : Matrix J J ℂ) b c ≠ 0 at h
  simp only [not_or] at hn
  exact h (by rw [Matrix.sub_apply,single_apply,single_apply,if_neg (fun e ↦ hn.1 ⟨e.1.symm,e.2.symm⟩),
    if_neg (fun e ↦ hn.2 ⟨e.1.symm,e.2.symm⟩),sub_zero])

theorem supported_unit (i k : I) : Supported s (R (j i) (j k)).val := by
  intro b c h
  rcases E.locations i k b c h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨(E.support _).mpr (.inl (E.eigen _)),(E.support _).mpr (.inl (E.eigen _))⟩
  exact ⟨(E.support _).mpr (.inr (by rw [E.odd,E.eigen])),
    (E.support _).mpr (.inr (by rw [E.odd,E.eigen]))⟩

theorem central_unit (i k : I) : ⁅(R (j i) (j k)).val,diagonal d⁆ = 0 := by
  rw [commute_diagonal_iff]
  intro b c h
  rcases E.locations i k b c h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [E.eigen,E.eigen]
  rw [E.odd,E.odd,E.eigen,E.eigen]

theorem restrict_unit (i k : I) :
    (R (j i) (j k)).val.submatrix j j = single i k 1 := by
  change (single (j i) (j k) (1 : ℂ) - single (o (j k)) (o (j i)) 1).submatrix j j = _
  ext b c
  simp only [submatrix_apply,Matrix.sub_apply,single_apply,E.injective.eq_iff,
    (E.disjoint b k).symm,false_and,ite_false,sub_zero]

end PairedLevel

end ClassicalFPP.CompactFactor
