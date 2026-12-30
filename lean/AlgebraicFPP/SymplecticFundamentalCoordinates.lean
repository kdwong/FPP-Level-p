import SharedGK.Modules.Basic
import ClassicalFPP.SectionFiveHighestDominance
import ClassicalFPP.SectionFiveMinusculeBase
import ClassicalFPP.SectionFiveMinusculeCoroots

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
open SectionFive
attribute [local instance] isKilling_sp
set_option maxHeartbeats 1000000

variable {n : ℕ}

local notation "𝔥" => minusculeCartan (I := Fin (n + 1))
local notation "𝔰" => LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ


private theorem dual_basis_value {I V : Type} [DecidableEq I] [AddCommGroup V] [Module ℂ V]
    (c : Module.Basis I ℂ V) (i j : I) :
    c.coord i (c j) = if i = j then 1 else 0 := by
  rw [Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply]
  by_cases h : i = j
  · subst j
    simp
  · simp [h,Ne.symm h]

/-- The fundamental weight at a node of type C is the sum of the
coordinate weights up to and including that node. -/
theorem symplectic_fundamental_coordinate
    (b : (IsKilling.rootSystem 𝔥).Base) (s : b.support ≃ Fin (n + 1))
    (hs : ∀ i : b.support, (IsKilling.rootSystem 𝔥).root i = minusculeSimpleWeight (s i))
    (a : b.support) : b.toCoweightBasis.coord a =
      minusculeRowWeight (fun i ↦ if i ≤ s a then 1 else 0) := by
  classical
  let ν : Fin (n + 1) → ℂ := fun i ↦ if i ≤ s a then 1 else 0
  apply b.toCoweightBasis.ext
  intro i
  refine (dual_basis_value b.toCoweightBasis a i).trans ?_
  have e : b.toCoweightBasis i = IsKilling.coroot i.val.val :=
    b.toCoweightBasis_apply i
  refine Eq.trans ?_ (congrArg (minusculeRowWeight ν) e.symm)
  have h : ∀ H : 𝔥, i.val.val H = minusculeSimpleWeight (s i) H :=
    fun H ↦ LinearMap.congr_fun (hs i) H
  change (if a = i then (1 : ℂ) else 0) = minusculeRowWeight ν (IsKilling.coroot i.val.val)
  by_cases hl : (s i).val + 1 < n + 1
  · have hinc (k : Fin (n+1)) : k.val + 1 < n + 1 → k < Order.succ k := by
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · simp
      · intro _
        rw [Fin.orderSucc_castSucc]
        exact j.castSucc_lt_succ
    have hi := hinc (s i) hl
    have hr (H : 𝔥) : i.val.val H = minusculeCartanCoordinate (s i) H -
        minusculeCartanCoordinate (Order.succ (s i)) H := by
      simpa [minusculeSimpleWeight,hl] using h H
    rw [minusculeRowWeight_difference_coroot ν i.val _ _ hi.ne hr]
    rcases lt_trichotomy (s i) (s a) with ha | ha | ha
    · have he : a ≠ i := fun e ↦ ha.ne (congrArg s e.symm)
      simp [ν,he,ha.le,Order.succ_le_of_lt ha]
    · have he := s.injective ha
      subst a
      simp [ν,not_le.mpr hi]
    · have he : a ≠ i := fun e ↦ ha.ne (congrArg s e)
      simp [ν,he,not_le.mpr ha,not_le.mpr (ha.trans hi)]
  · have hr (H : 𝔥) : i.val.val H = 2 * minusculeCartanCoordinate (s i) H := by
      simpa [minusculeSimpleWeight,hl] using h H
    rw [minusculeRowWeight_long_coroot ν i.val _ hr]
    have he : s i ≤ s a ↔ a = i :=
      ⟨fun hle ↦ s.injective (show s a = s i by omega),fun e ↦ (congrArg s e.symm).le⟩
    simp [ν,he]

end InvariantDifferentials
end ABPTV
end ClassicalFPP
