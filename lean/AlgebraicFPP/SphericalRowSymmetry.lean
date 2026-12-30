import AlgebraicFPP.SphericalRowCancellation

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP.SectionNine.CompactInduction
open ActiveBlock SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n t : ℕ}
local notation "I" => Fin (n+1)
local notation "T" => Fin t
local notation "J" => Fin (n+1) × Fin t
local notation "N" => (n+1)*t
local notation "Full" => Matrix (Fin (n+1) × Fin t) (Fin (n+1) × Fin t) ℂ
local notation "Flat" => Matrix (Fin ((n+1)*t)) (Fin ((n+1)*t)) ℂ

/-- If negation preserves the multiset of the full Cartan parameters,
the ordered split parameters occur in opposite pairs. -/
theorem sphericalRow_opposite [NeZero t] {ν : I → ℝ} (hν : Antitone ν)
    (e : Equiv.Perm (Fin ((n+1)*t)))
    (he : ∀ k, sphericalRow t ν (e k) = sphericalRow t (-ν) k) :
    ∀ j, ν (Fin.rev j) = -ν j := by
  let μ : I → ℝ := fun i ↦ -ν (Fin.rev i)
  have hμ : Antitone μ := fun _ _ hij ↦ neg_le_neg (hν (Fin.rev_le_rev.mpr hij))
  let w : Equiv.Perm (Fin ((n+1)*t)) :=
    ((lowerOrder n t).symm.trans (Equiv.prodCongr Fin.revPerm (Equiv.refl T))).trans
      (lowerOrder n t)
  have h : ν = μ := by
    apply sphericalRow_cancel hν hμ (w.trans e)
    intro k
    change sphericalRow t ν (e (w k)) = _
    rw [he]
    obtain ⟨⟨i,a⟩,rfl⟩ := (lowerOrder n t).surjective k
    have hw : w (lowerOrder n t (i,a)) = lowerOrder n t (Fin.rev i,a) := by
      dsimp only [w,Equiv.trans_apply]
      rw [Equiv.symm_apply_apply]
      rfl
    rw [hw,sphericalRow_block,sphericalRow_block]
    rfl
  intro j
  have h' := congrFun h (Fin.rev j)
  change ν (Fin.rev j) = -ν (Fin.rev (Fin.rev j)) at h'
  simpa only [Fin.rev_rev] using h'

end ClassicalFPP.SectionNine.CompactInduction
