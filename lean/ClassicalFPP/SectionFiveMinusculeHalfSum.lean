import ClassicalFPP.SectionFiveMinusculeWeyl
import ClassicalFPP.DominantCharacter
import Mathlib.Tactic.Module

/-! The symplectic half-sum and uniqueness of a dominant shifted Weyl weight. -/

noncomputable section
open LieAlgebra LieModule
open scoped Classical BigOperators

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

alias simple_coroot_complex_halfSum := ClassicalFPP.simple_coroot_complex_halfSum

variable {n : ℕ}
local notation "𝔥" => minusculeCartan (I := Fin (n + 1))
local notation "P" => IsKilling.rootSystem 𝔥

def minusculeRho (b : (P).Base) : Module.Dual ℂ 𝔥 :=
  (1 / 2 : ℂ) • ∑ α ∈ Finset.univ.filter b.IsPos, (P).root α

theorem minusculeRho_eq_row (b : (P).Base) (s : b.support ≃ Fin (n + 1))
    (hcoord : ∀ i : b.support, (P).root i = minusculeSimpleWeight (s i)) :
    minusculeRho b = minusculeRowWeight (fun i ↦ ((n + 1 - i.val : ℕ) : ℂ)) := by
  classical
  apply b.toCoweightBasis.ext
  intro i
  rw [b.toCoweightBasis_apply]
  have hr := simple_coroot_complex_halfSum (P) b i.val i.property
  change minusculeRho b (IsKilling.coroot i.val.val) = 1 at hr
  change minusculeRho b (IsKilling.coroot i.val.val) =
    minusculeRowWeight (fun j ↦ ((n + 1 - j.val : ℕ) : ℂ)) (IsKilling.coroot i.val.val)
  rw [hr]
  by_cases hi : (s i).val < n
  · let j : Fin n := ⟨(s i).val, hi⟩
    have hsi : s i = j.castSucc := Fin.ext rfl
    have hα (H : 𝔥) : i.val.val H =
        minusculeCartanCoordinate j.castSucc H - minusculeCartanCoordinate j.succ H := by
      have hh := LinearMap.congr_fun (hcoord i) H
      change i.val.val H = minusculeSimpleWeight (s i) H at hh
      simpa [hsi, minusculeSimpleWeight, show j.val + 1 < n + 1 by omega,
        Fin.orderSucc_castSucc] using hh
    rw [minusculeRowWeight_difference_coroot _ i.val j.castSucc j.succ
      (ne_of_lt j.castSucc_lt_succ) hα]
    have he : n + 1 - j.castSucc.val = (n + 1 - j.succ.val) + 1 := by
      simp only [Fin.val_castSucc, Fin.val_succ]
      omega
    rw [he, Nat.cast_add, Nat.cast_one]
    ring
  · have hsi : s i = Fin.last n := Fin.ext (by
      simp only [Fin.val_last]
      have := (s i).isLt
      omega)
    have hα (H : 𝔥) : i.val.val H = 2 * minusculeCartanCoordinate (Fin.last n) H := by
      have hh := LinearMap.congr_fun (hcoord i) H
      change i.val.val H = minusculeSimpleWeight (s i) H at hh
      simpa [hsi, minusculeSimpleWeight, LinearMap.smul_apply, smul_eq_mul] using hh
    rw [minusculeRowWeight_long_coroot _ i.val (Fin.last n) hα]
    simp

theorem minuscule_dominant_shifted_weyl_eq (b : (P).Base) (s : b.support ≃ Fin (n + 1))
    (hcoord : ∀ i : b.support, (P).root i = minusculeSimpleWeight (s i))
    (μ ν : Weight (n + 1)) (hμ : Antitone μ) (hν : Antitone ν) (w : (P).weylGroup)
    (h : minusculeRowWeight (fun i ↦ (μ i : ℂ)) + minusculeRho b =
      RootPairing.Equiv.weightEquiv _ _ w.1
        (minusculeRowWeight (fun i ↦ (ν i : ℂ)) + minusculeRho b)) : μ = ν := by
  let a : Weight (n + 1) := fun i ↦ μ i + (n + 1 - i.val)
  let c : Weight (n + 1) := fun i ↦ ν i + (n + 1 - i.val)
  have ha : Antitone a := by
    intro i j hij
    have := hμ hij
    have hv : i.val ≤ j.val := hij
    dsimp [a]
    omega
  have hc : Antitone c := by
    intro i j hij
    have := hν hij
    have hv : i.val ≤ j.val := hij
    dsimp [c]
    omega
  have hr (γ : Weight (n + 1)) :
      minusculeRowWeight (fun i ↦ ((γ i + (n + 1 - i.val) : ℕ) : ℂ)) =
        minusculeRowWeight (fun i ↦ (γ i : ℂ)) + minusculeRho b := by
    rw [minusculeRho_eq_row b s hcoord]
    simp only [minusculeRowWeight, Nat.cast_add, add_smul, Finset.sum_add_distrib]
  have he := minuscule_dominant_weyl_eq a c ha hc w (by
    change minusculeRowWeight (fun i ↦ ((μ i + (n + 1 - i.val) : ℕ) : ℂ)) =
      RootPairing.Equiv.weightEquiv _ _ w.1
        (minusculeRowWeight (fun i ↦ ((ν i + (n + 1 - i.val) : ℕ) : ℂ)))
    rw [hr, hr]
    exact h)
  funext i
  have hi := congrFun he i
  dsimp [a, c] at hi
  omega

end ClassicalFPP.SectionFive
