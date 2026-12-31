import SharedGK.Modules.Basic
import AlgebraicFPP.PlanePositiveFlags

/-! Nonnegative and strictly positive gradings on an intermediate centralizer. -/
noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 480000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing
open SectionSeven.SignedOrder OrdinaryInduction
variable {ι J : Type} [Fintype ι] [Fintype J] [DecidableEq J]
    {R : MatrixResolution ι J} {d c : ι → ℝ} {X Y : Matrix J J ℂ}

namespace MatrixResolution.Grading

variable {g : Type} [LieRing g] [LieAlgebra ℂ g]
    {L : g →ₗ⁅ℂ⁆ Matrix J J ℂ} {H Z : g}


theorem strictly_positive (hX : R.Grading (L H) d) (hl : Function.Injective L) (T : g) :
    T ∈ positiveAdjointSpace H ↔ ∀ i j, d i ≤ d j → R.block i j (L T) = 0 := by
  refine ⟨fun h i j e ↦ hX.positive_entry h e,?_⟩
  intro e
  have hm := hX.mem_sum hl T (fun t ↦ 0 < t) fun i j hn ↦
    e i j (le_of_not_gt (fun h ↦ hn (sub_pos.mpr h)))
  change T ∈ ⨆ z : ℂ, ⨆ (_ : 0 < z.re), (ad ℂ g H).eigenspace z
  exact (show (⨆ t : {x : ℝ // 0 < x}, (ad ℂ g H).eigenspace (t.val:ℂ)) ≤
    ⨆ z : ℂ, ⨆ (_ : 0 < z.re), (ad ℂ g H).eigenspace z from
      iSup_le fun t ↦ le_iSup_of_le (t.val:ℂ) (le_iSup_of_le t.property le_rfl)) hm

variable {b : ι → ℝ} {W : LieSubalgebra ℂ g} {D : W}
    (hl : Function.Injective L) (hz : R.Grading (L Z) b)
    (hw : W = SRV.elementCentralizer Z)
    (hX : R.Grading (L H) d)
    (hD : R.Grading ((L.comp W.incl) D) c)
    (he : ∀ i j, b i = b j → (d i < d j ↔ c i < c j))

include hz hw
theorem other_degree (T : W) (i j : ι) (h : b i ≠ b j) : R.block i j (L T.val) = 0 := by
  have ht : ⁅Z,T.val⁆ = 0 :=
    (congrArg (fun U : LieSubalgebra ℂ g ↦ T.val ∈ U) hw).mp T.property
  exact hz.eigen_block (c := 0)
    (by rw [← L.map_lie,ht,map_zero,Complex.ofReal_zero,zero_smul]) i j (sub_ne_zero.mpr h)

include hl hX hD he

theorem on_centralizer :
    (nonnegativeAdjointSubalgebra H).comap W.incl = nonnegativeAdjointSubalgebra D := by
  have hi : Function.Injective (L.comp W.incl) := fun _ _ e ↦ Subtype.ext (hl e)
  ext T
  change T.val ∈ nonnegativeAdjointSubalgebra H ↔ _
  rw [hX.mem_iff hl,hD.mem_iff hi]
  constructor
  · intro h i j hh
    by_cases e : b i = b j
    · exact h i j ((he i j e).mpr hh)
    exact other_degree hz hw T i j e
  intro h i j hh
  by_cases e : b i = b j
  · exact h i j ((he i j e).mp hh)
  exact other_degree hz hw T i j e

theorem positive_on_centralizer (T : W) :
    T.val ∈ positiveAdjointSpace H ↔ T ∈ positiveAdjointSpace D := by
  have hi : Function.Injective (L.comp W.incl) := fun _ _ e ↦ Subtype.ext (hl e)
  rw [hX.strictly_positive hl,hD.strictly_positive hi]
  constructor
  · intro h i j hh
    by_cases e : b i = b j
    · exact h i j (le_of_not_gt (fun h ↦ hh.not_gt ((he j i e.symm).mp h)))
    exact other_degree hz hw T i j e
  intro h i j hh
  by_cases e : b i = b j
  · exact h i j (le_of_not_gt (fun h ↦ hh.not_gt ((he j i e.symm).mpr h)))
  exact other_degree hz hw T i j e

#print axioms on_centralizer
#print axioms positive_on_centralizer
end MatrixResolution.Grading
end ClassicalFPP
