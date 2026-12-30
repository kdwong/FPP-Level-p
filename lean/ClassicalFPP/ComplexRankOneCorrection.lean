import ClassicalFPP.ComplexRankOneDirections
import ClassicalFPP.OrdinaryGradedProjection

/-! The correction on a parabolic obtained by erasing its last split height. -/
noncomputable section
open LieAlgebra
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP

namespace ComplexRankOne
variable {g ι : Type} [LieRing g] [LieAlgebra ℂ g] (L : ComplexRankOne g ι)
local notation "E" => L.e
local notation "F" => L.f
local notation "H" => L.coroot
local notation "A" => L.axis
local notation "B" => L.form
local notation "P" i:arg => L.down i
local notation "Q" i:arg => L.up i

theorem cycle (X Y Z : g) : B X ⁅Y,Z⁆ = B ⁅Z,X⁆ Y := by
  rw [L.symm,← L.invariant,L.symm Y]

/-- The form vanishes between a compact vector and both noncompact
rows. Its action on the two distinguished vectors lies in these rows. -/
structure CompactAction [Fintype ι] (X : g) : Prop where
  e : B E X = 0
  f : B F X = 0
  ep : ∀ i, B (L.ep i) X = 0
  fp : ∀ i, B (L.fp i) X = 0
  pos : L.InPositive ⁅X,E⁆
  neg : L.InNegative ⁅X,F⁆

variable [Fintype ι] {L} {X : g}

theorem CompactAction.correct_e (h : L.CompactAction X) :
    ⁅L.correction X,E⁆ = ⁅X,E⁆ := by
  rw [L.correction_e]
  have he := h.pos
  unfold InPositive at he
  apply Eq.trans _ he.symm
  simp only [defect,axialRoot,downDefect,upperRoot,map_add,map_sub,LinearMap.add_apply,
    LinearMap.sub_apply,h.e,h.f,h.fp,L.cycle,sub_zero,add_zero,coroot,up]

theorem CompactAction.correct_f (h : L.CompactAction X) :
    ⁅L.correction X,F⁆ = ⁅X,F⁆ := by
  rw [L.correction_f]
  have he := h.neg
  unfold InNegative at he
  apply Eq.trans _ he.symm
  have h₀ : ⁅F,E⁆ = -H := (lie_skew F E).symm
  have h₁ (i : ι) : ⁅F,L.ep i⁆ = -(P i) := (lie_skew F (L.ep i)).symm
  simp only [defect,axialRoot,upDefect,lowerRoot,map_add,map_sub,LinearMap.add_apply,
    LinearMap.sub_apply,h.e,h.f,h.ep,L.cycle,sub_zero,add_zero,h₀,h₁,map_neg,
    LinearMap.neg_apply,neg_smul,Finset.sum_neg_distrib,neg_add]

/-- An element of the coarser parabolic is a sum of an element of
the minimal parabolic and a compact vector centralizing the preceding
split directions. Its correction belongs to the required compact
directions and subtracting it gives an element of the minimal parabolic. -/
theorem correct_mem {S Y Z : g} (h : L.Commutes (S-A))
    (hz : Z ∈ nonnegativeAdjointSubalgebra S) (hx : L.CompactAction X)
    (he : ⁅S-A,X⁆ = 0) (hy : Y = Z + X) :
    Y - L.correction Y ∈ nonnegativeAdjointSubalgebra S := by
  rw [hy,map_add,L.correction_zero h hz,zero_add,add_sub_assoc]
  apply (nonnegativeAdjointSubalgebra S).add_mem hz
  apply Submodule.mem_iSup_of_mem ⟨0,le_refl 0⟩
  apply Module.End.mem_eigenspace_iff.mpr
  change ⁅S,X-L.correction X⁆ = (0:ℂ) • _
  rw [zero_smul]
  have hh : ⁅S-A,X-L.correction X⁆ = 0 := by
    rw [lie_sub,he,L.correction_commutes h,sub_zero]
  have ha : ⁅A,X-L.correction X⁆ = 0 := by
    rw [← lie_skew,axis,LieRing.lie_add,sub_lie,sub_lie,hx.correct_e,hx.correct_f,
      sub_self,sub_self,add_zero,neg_zero]
  rwa [sub_lie,ha,sub_zero] at hh

end ComplexRankOne
end ClassicalFPP
