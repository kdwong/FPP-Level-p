import ClassicalFPP.SectionFiveMinusculeCoroots
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DominantVermaQuotient

/-! Dominant compact rows give actual nonzero finite symplectic Verma quotients.
Irreducibility of these quotients is not asserted. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ}
local notation "𝔤" => LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ
local notation "𝔥" => minusculeCartan (I := Fin (n + 1))
local notation "U" => UniversalEnvelopingAlgebra ℂ 𝔤
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

theorem minusculeRowWeight_dominant (μ : Weight (n + 1)) (hμ : Antitone μ)
    (b : (IsKilling.rootSystem 𝔥).Base) (s : b.support ≃ Fin (n + 1))
    (hcoord : ∀ i : b.support, (IsKilling.rootSystem 𝔥).root i = minusculeSimpleWeight (s i)) :
    ∀ i : b.support, ∃ m : ℕ,
      minusculeRowWeight (fun j ↦ (μ j : ℂ)) (IsKilling.coroot i.val.val) = (m : ℂ) := by
  intro i
  by_cases hi : (s i).val < n
  · let j : Fin n := ⟨(s i).val, hi⟩
    have hsi : s i = j.castSucc := Fin.ext rfl
    have hj : j.val + 1 < n + 1 := Nat.add_lt_add_right j.isLt 1
    have hα (H : 𝔥) : i.val.val H =
        minusculeCartanCoordinate j.castSucc H - minusculeCartanCoordinate j.succ H := by
      have hh := LinearMap.congr_fun (hcoord i) H
      change i.val.val H = minusculeSimpleWeight (s i) H at hh
      simpa [hsi, minusculeSimpleWeight, hj, Fin.orderSucc_castSucc] using hh
    refine ⟨μ j.castSucc - μ j.succ, ?_⟩
    rw [minusculeRowWeight_difference_coroot _ i.val j.castSucc j.succ
      (ne_of_lt j.castSucc_lt_succ) hα, Nat.cast_sub (hμ j.castSucc_le_succ)]
  · have hsi : s i = Fin.last n := Fin.ext (by
      simp only [Fin.val_last]
      have := (s i).isLt
      omega)
    have hα (H : 𝔥) : i.val.val H = 2 * minusculeCartanCoordinate (Fin.last n) H := by
      have hh := LinearMap.congr_fun (hcoord i) H
      change i.val.val H = minusculeSimpleWeight (s i) H at hh
      simpa [hsi, minusculeSimpleWeight, LinearMap.smul_apply, smul_eq_mul] using hh
    exact ⟨μ (Fin.last n), minusculeRowWeight_long_coroot _ i.val (Fin.last n) hα⟩

set_option maxHeartbeats 2600000 in
theorem exists_minuscule_finite_verma_quotient (μ : Weight (n + 1)) (hμ : Antitone μ) :
    let χ := minusculeRowWeight (fun j ↦ (μ j : ℂ))
    ∃ (base : (IsKilling.rootSystem 𝔥).Base) (s : base.support ≃ Fin (n + 1))
      (H : 𝔥) (m : base.support → ℕ),
      (∀ i : base.support, (IsKilling.rootSystem 𝔥).root i = minusculeSimpleWeight (s i)) ∧
      (∀ α : (𝔥).root, base.IsPos α ↔ 0 < (α.1 H).re) ∧
      (∀ α : (𝔥).root, (α.1 H).re ≠ 0) ∧
      minusculePositiveAlgebra n = positiveRootSubalgebra 𝔥 H ∧
      (∀ i : base.support, χ (IsKilling.coroot i.val.val) = (m i : ℂ)) ∧
      let b := nonnegativeRootSubalgebra 𝔥 H
      let p := positiveRootSubalgebra 𝔥 H
      let q := positiveRootSubalgebra 𝔥 (-H)
      ∃ (hb : 𝔥 ≤ b) (hp : p ≤ b) (d : b →ₗ⁅ℂ⁆ Module.End ℂ ℂ) (F : base.support → q),
        (∀ Y : 𝔥, d ((𝔥).inclusion hb Y) 1 = χ Y) ∧
        (∀ X : p, d (p.inclusion hp X) 1 = 0) ∧
        (∀ i, F i ≠ 0 ∧ (F i : 𝔤) ∈ rootSpace 𝔥 (-(i.val.val : 𝔥 → ℂ))) ∧
        let v := compactLieInducedGenerator b d 1
        let w (i : base.support) := (ι (F i : 𝔤)) ^ (m i + 1) • v
        let N := Submodule.span U (Set.range w)
        N.mkQ v ≠ 0 ∧ Module.Finite ℂ (compactLieInducedModule b d ⧸ N) := by
  classical
  intro χ
  obtain ⟨base, s, H, hcoord, hbase, hreg, hpos⟩ := exists_minusculePositiveAlgebra n
  choose m hm using minusculeRowWeight_dominant μ hμ base s hcoord
  refine ⟨base, s, H, m, hcoord, hbase, hreg, hpos, hm, ?_⟩
  exact exists_nonzero_finite_verma_quotient_of_dominant_weight (g := 𝔤) 𝔥 H hreg base hbase χ m hm

end ClassicalFPP.SectionFive
