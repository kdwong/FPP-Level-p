import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagMissingShort

/-! Restricted roots in the two flags at the last line of a split orthogonal group. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven.Axes
attribute [local instance 100] LieRing.ofAssociativeRing

open SectionSeven.SignedOrder
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g}
  {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]
namespace SplitMatrices
variable (F : SplitMatrices P r J)
local notation "G" => ℂ ⊗[ℝ] g

/-- If a block of the image of the orthogonal Lie algebra is nonzero, the
difference of its two weights occurs on the Lie algebra itself. -/
theorem joint_of_entry {i j : Spaces r} {X : G}
    (hx : F.R.block i j (F.L X) ≠ 0) :
    F.Joint (fun z ↦ eigenvalue z i - eigenvalue z j) := by
  let μ (p : Spaces r × Spaces r) (z : Fin r → ℝ) :=
    eigenvalue z p.1 - eigenvalue z p.2
  let d (p : Spaces r × Spaces r) (Y : G) := F.R.block p.1 p.2 (F.L Y)
  have cut (p q : Spaces r × Spaces r) (z : Fin r → ℝ) (Y : G) :
      d p (⁅F.H z,Y⁆ - (μ q z : ℂ) • Y) = ((μ p z : ℂ) - μ q z) • d p Y := by
    simp only [d,map_sub,map_smul,F.L.map_lie,(F.axes z).bracket,sub_smul,μ]
  have isolate (s : Finset (Spaces r × Spaces r)) :
      ∃ Y : G, d (i,j) Y ≠ 0 ∧ ∀ p ∈ s, μ p ≠ μ (i,j) → d p Y = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨X,hx,by simp⟩
    | @insert q s _ ih =>
      obtain ⟨Y,hY,hs⟩ := ih
      by_cases he : μ q = μ (i,j)
      · refine ⟨Y,hY,?_⟩
        intro p hp hn
        exact hs p ((Finset.mem_insert.mp hp).resolve_left (by rintro rfl; contradiction)) hn
      obtain ⟨z,hz⟩ : ∃ z, μ (i,j) z ≠ μ q z := by
        by_contra! h
        exact he (funext h).symm
      refine ⟨⁅F.H z,Y⁆ - (μ q z : ℂ) • Y,?_,?_⟩
      · rw [cut]
        exact smul_ne_zero (sub_ne_zero.mpr (Complex.ofReal_injective.ne hz)) hY
      intro p hp hn
      rw [cut]
      rcases Finset.mem_insert.mp hp with h|h
      · rw [h,sub_self,zero_smul]
      rw [hs p h hn,smul_zero]
  obtain ⟨Y,hY,hs⟩ := isolate Finset.univ
  refine ⟨Y,?_,?_⟩
  · rintro rfl
    apply hY
    simp [d]
  intro z
  apply sub_eq_zero.mp
  apply F.faithful
  rw [map_zero]
  apply F.R.ext_block
  intro k l
  rw [map_zero]
  change d (k,l) (⁅F.H z,Y⁆ - (μ (i,j) z : ℂ) • Y) = 0
  rw [cut]
  by_cases he : μ (k,l) = μ (i,j)
  · rw [he,sub_self,zero_smul]
  rw [hs _ (Finset.mem_univ _) he,smul_zero]

#print axioms joint_of_entry
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
