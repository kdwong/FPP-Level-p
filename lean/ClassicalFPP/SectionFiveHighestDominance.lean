import ClassicalFPP.SectionFiveMinusculeHalfSum
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PositiveRootHighestWeight

/-! Highest weights in finite-dimensional symplectic modules are dominant compact rows. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical BigOperators

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

theorem minusculeRowWeight_coordinates {I : Type*} [Fintype I] [DecidableEq I]
    (χ : Module.Dual ℂ (minusculeCartan (I := I))) :
    minusculeRowWeight (minusculeWeightCoordinates χ) = χ := by
  let B := (Pi.basisFun ℂ I).map minusculeCartanEquiv.symm
  have hB (i : I) : B i = minusculeDiagonal (Pi.single i 1) := by
    apply minusculeCartanEquiv.injective
    simp only [B, Module.Basis.map_apply, Pi.basisFun_apply, LinearEquiv.apply_symm_apply]
    ext j
    change (Pi.single i 1 : I → ℂ) j = minusculeCartanCoordinate j (minusculeDiagonal (Pi.single i 1))
    rw [minusculeCartanCoordinate_diagonal]
  apply B.ext
  intro i
  rw [hB]
  exact minusculeWeightCoordinates_row (minusculeWeightCoordinates χ) i

theorem highest_weight_coroot_nat
    {g V : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g] [IsKilling ℂ g]
    [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V] [Module.Finite ℂ V]
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (H : h) (χ : Module.Dual ℂ h) (v : V)
    (hv : IsHighestWeightVector h (positiveRootSubalgebra h H) χ v)
    (α : h.root) (hα : 0 < (α.1 H).re) :
    ∃ m : ℕ, χ (IsKilling.coroot α.1) = (m : ℂ) := by
  have ha := h.isNonZero_coe_root α
  obtain ⟨T, E, F, ht, hE, hF⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero ha
  have hT : T = (IsKilling.coroot α.1 : g) := ht.h_eq_coroot ha hE hF
  have hpos : E ∈ positiveRootSubalgebra h H := by
    change E ∈ ⨆ a : Module.Dual ℂ h, ⨆ (_ : 0 < (a H).re), rootSpace h (a : h → ℂ)
    exact LieSubmodule.mem_iSup_of_mem (α.1 : Module.Dual ℂ h)
      (LieSubmodule.mem_iSup_of_mem hα hE)
  have hp : ht.HasPrimitiveVectorWith v (χ (IsKilling.coroot α.1)) :=
    ⟨hv.1, by rw [hT]; exact (LieModule.mem_weightSpace _ _).mp hv.2.1 _, hv.2.2 E hpos⟩
  exact hp.exists_nat

variable {n : ℕ}
local notation "𝔥" => minusculeCartan (I := Fin (n + 1))
local notation "P" => IsKilling.rootSystem 𝔥

theorem exists_dominant_row_of_simple_coroot_nat (χ : Module.Dual ℂ 𝔥)
    (b : (P).Base) (s : b.support ≃ Fin (n + 1))
    (hcoord : ∀ i : b.support, (P).root i = minusculeSimpleWeight (s i))
    (hdom : ∀ i : b.support, ∃ m : ℕ, χ (IsKilling.coroot i.val.val) = (m : ℂ)) :
    ∃ μ : Weight (n + 1), Antitone μ ∧ χ = minusculeRowWeight (fun i ↦ (μ i : ℂ)) := by
  let a := minusculeWeightCoordinates χ
  have he : minusculeRowWeight a = χ := minusculeRowWeight_coordinates χ
  have hshort (j : Fin n) : ∃ m : ℕ, a j.castSucc - a j.succ = (m : ℂ) := by
    let i := s.symm j.castSucc
    have hsi : s i = j.castSucc := s.apply_symm_apply _
    have hα (H : 𝔥) : i.val.val H =
        minusculeCartanCoordinate j.castSucc H - minusculeCartanCoordinate j.succ H := by
      have hh := LinearMap.congr_fun (hcoord i) H
      change i.val.val H = minusculeSimpleWeight (s i) H at hh
      simpa [hsi, minusculeSimpleWeight, show j.val + 1 < n + 1 by omega,
        Fin.orderSucc_castSucc] using hh
    obtain ⟨m, hm⟩ := hdom i
    refine ⟨m, ?_⟩
    exact (minusculeRowWeight_difference_coroot a i.val j.castSucc j.succ
      (ne_of_lt j.castSucc_lt_succ) hα).symm.trans
      ((congrArg (fun f : Module.Dual ℂ 𝔥 ↦ f (IsKilling.coroot i.val.val)) he).trans hm)
  have hlast : ∃ m : ℕ, a (Fin.last n) = (m : ℂ) := by
    let i := s.symm (Fin.last n)
    have hsi : s i = Fin.last n := s.apply_symm_apply _
    have hα (H : 𝔥) : i.val.val H = 2 * minusculeCartanCoordinate (Fin.last n) H := by
      have hh := LinearMap.congr_fun (hcoord i) H
      change i.val.val H = minusculeSimpleWeight (s i) H at hh
      simpa [hsi, minusculeSimpleWeight, LinearMap.smul_apply, smul_eq_mul] using hh
    obtain ⟨m, hm⟩ := hdom i
    exact ⟨m, (minusculeRowWeight_long_coroot a i.val (Fin.last n) hα).symm.trans
      ((congrArg (fun f : Module.Dual ℂ 𝔥 ↦ f (IsKilling.coroot i.val.val)) he).trans hm)⟩
  have ha (i : Fin (n + 1)) : ∃ m : ℕ, a i = (m : ℂ) := by
    induction i using Fin.reverseInduction with
    | last => exact hlast
    | cast j ih =>
      obtain ⟨m, hm⟩ := hshort j
      obtain ⟨k, hk⟩ := ih
      refine ⟨m + k, ?_⟩
      rw [hk] at hm
      push_cast
      linear_combination hm
  choose μ hμ using ha
  refine ⟨μ, Fin.antitone_iff_succ_le.mpr (fun j ↦ ?_), ?_⟩
  · obtain ⟨m, hm⟩ := hshort j
    rw [hμ, hμ] at hm
    have hc : (μ j.succ : ℂ) + (m : ℂ) = (μ j.castSucc : ℂ) := by linear_combination -hm
    have hn : μ j.succ + m = μ j.castSucc := by exact_mod_cast hc
    omega
  · rw [← he]
    congr 1
    exact funext hμ

theorem highest_weight_is_dominant_row
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    [LieRingModule (LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ) V]
    [LieModule ℂ (LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ) V] [Module.Finite ℂ V]
    (b : (P).Base) (s : b.support ≃ Fin (n + 1))
    (hcoord : ∀ i : b.support, (P).root i = minusculeSimpleWeight (s i))
    (H : 𝔥) (hbase : ∀ i : b.support, 0 < (i.val.val H).re)
    (χ : Module.Dual ℂ 𝔥) (v : V)
    (hv : IsHighestWeightVector 𝔥 (positiveRootSubalgebra 𝔥 H) χ v) :
    ∃ μ : Weight (n + 1), Antitone μ ∧ χ = minusculeRowWeight (fun i ↦ (μ i : ℂ)) :=
  exists_dominant_row_of_simple_coroot_nat χ b s hcoord
    fun i ↦ highest_weight_coroot_nat 𝔥 H χ v hv i.val (hbase i)

end ClassicalFPP.SectionFive
