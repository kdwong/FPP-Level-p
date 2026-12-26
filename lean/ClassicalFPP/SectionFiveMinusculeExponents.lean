import ClassicalFPP.SectionFiveMinusculeCoroots
import ClassicalFPP.SectionFiveMinusculePresentation

/-! The canonical simple-root relations have the prescribed compact-row exponents. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ}
local notation "𝔥" => minusculeCartan (I := Fin (n + 1))

def minusculeSimpleIndex (n : ℕ) : Fin (n + 1) ≃ Fin n ⊕ Unit :=
  finSuccEquivLast.trans (Equiv.optionEquivSumPUnit _)

theorem minusculeIndexedRoot_eq (i : Fin (n + 1)) :
    minusculeIndexedRoot n i = minusculeSimpleSymplecticRoot n (minusculeSimpleIndex n i) := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;>
    simp [minusculeIndexedRoot, minusculeSimpleSymplecticRoot, minusculeSimpleIndex]

theorem minuscule_simple_exponent (μ : Weight (n + 1)) (hμ : Antitone μ)
    (base : (IsKilling.rootSystem 𝔥).Base) (s : base.support ≃ Fin (n + 1))
    (hcoord : ∀ i : base.support, (IsKilling.rootSystem 𝔥).root i = minusculeSimpleWeight (s i))
    (i : base.support) (m : ℕ)
    (hm : minusculeRowWeight (fun j ↦ (μ j : ℂ)) (IsKilling.coroot i.val.val) = (m : ℂ)) :
    m + 1 = minusculeRootExponent n μ (minusculeSimpleIndex n (s i)) := by
  by_cases hi : (s i).val < n
  · let j : Fin n := ⟨(s i).val, hi⟩
    have hsi : s i = j.castSucc := Fin.ext rfl
    have hj : j.val + 1 < n + 1 := Nat.add_lt_add_right j.isLt 1
    have hα (H : 𝔥) : i.val.val H =
        minusculeCartanCoordinate j.castSucc H - minusculeCartanCoordinate j.succ H := by
      have hh := LinearMap.congr_fun (hcoord i) H
      change i.val.val H = minusculeSimpleWeight (s i) H at hh
      simpa [hsi, minusculeSimpleWeight, hj, Fin.orderSucc_castSucc] using hh
    have he : (m : ℂ) = ((μ j.castSucc - μ j.succ : ℕ) : ℂ) :=
      hm.symm.trans ((minusculeRowWeight_difference_coroot _ i.val j.castSucc j.succ
        (ne_of_lt j.castSucc_lt_succ) hα).trans (Nat.cast_sub (hμ j.castSucc_le_succ)).symm)
    have hm' : m = μ j.castSucc - μ j.succ := Nat.cast_injective he
    simp [hsi, minusculeSimpleIndex, minusculeRootExponent, hm']
  · have hsi : s i = Fin.last n := Fin.ext (by
      simp only [Fin.val_last]
      have := (s i).isLt
      omega)
    have hα (H : 𝔥) : i.val.val H = 2 * minusculeCartanCoordinate (Fin.last n) H := by
      have hh := LinearMap.congr_fun (hcoord i) H
      change i.val.val H = minusculeSimpleWeight (s i) H at hh
      simpa [hsi, minusculeSimpleWeight, LinearMap.smul_apply, smul_eq_mul] using hh
    have hm' : m = μ (Fin.last n) :=
      Nat.cast_injective (hm.symm.trans (minusculeRowWeight_long_coroot _ i.val (Fin.last n) hα))
    simp [hsi, minusculeSimpleIndex, minusculeRootExponent, hm']

theorem minuscule_indexed_relations (μ : Weight (n + 1)) (hμ : Antitone μ)
    (base : (IsKilling.rootSystem 𝔥).Base) (s : base.support ≃ Fin (n + 1))
    (hcoord : ∀ i : base.support, (IsKilling.rootSystem 𝔥).root i = minusculeSimpleWeight (s i))
    (m : base.support → ℕ)
    (hm : ∀ i, minusculeRowWeight (fun j ↦ (μ j : ℂ)) (IsKilling.coroot i.val.val) = (m i : ℂ)) :
    Submodule.span (UniversalEnvelopingAlgebra ℂ (minusculePositiveAlgebra n))
      (Set.range fun i : base.support ↦
        (UniversalEnvelopingAlgebra.ι ℂ
          ⟨minusculeIndexedRoot n (s i), minusculeIndexedRoot_mem n (s i)⟩) ^ (m i + 1)) =
      minusculePositiveRelations n μ := by
  have hr (i : base.support) :
      (⟨minusculeIndexedRoot n (s i), minusculeIndexedRoot_mem n (s i)⟩ : minusculePositiveAlgebra n) =
        minusculePositiveRoot n (minusculeSimpleIndex n (s i)) := by
    apply Subtype.ext
    simpa only [minusculePositiveRoot] using minusculeIndexedRoot_eq (s i)
  simp_rw [hr, minuscule_simple_exponent μ hμ base s hcoord _ _ (hm _)]
  exact congrArg (Submodule.span _) (((minusculeSimpleIndex n).surjective.comp s.surjective).range_comp
    (minusculePositiveRelation n μ))

theorem exists_opposite_row_quotient_equiv (μ : Weight (n + 1)) (hμ : Antitone μ)
    (base : (IsKilling.rootSystem 𝔥).Base) (s : base.support ≃ Fin (n + 1))
    (hcoord : ∀ i : base.support, (IsKilling.rootSystem 𝔥).root i = minusculeSimpleWeight (s i))
    (H : 𝔥) (hpos : minusculePositiveAlgebra n = positiveRootSubalgebra 𝔥 H)
    (F : base.support → positiveRootSubalgebra 𝔥 (-H))
    (hF : ∀ i, F i ≠ 0 ∧ (F i : LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ) ∈
      rootSpace 𝔥 (-(i.val.val : 𝔥 → ℂ)))
    (m : base.support → ℕ)
    (hm : ∀ i, minusculeRowWeight (fun j ↦ (μ j : ℂ)) (IsKilling.coroot i.val.val) = (m i : ℂ)) :
    let J := Submodule.span (UniversalEnvelopingAlgebra ℂ (positiveRootSubalgebra 𝔥 (-H)))
      (Set.range fun i ↦ (UniversalEnvelopingAlgebra.ι ℂ (F i)) ^ (m i + 1))
    ∃ e : positiveRootSubalgebra 𝔥 (-H) ≃ₗ⁅ℂ⁆ minusculePositiveAlgebra n,
      (∀ X, (e X : LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ) = minusculeOpposite (X : _)) ∧
      ∃ q : (UniversalEnvelopingAlgebra ℂ (positiveRootSubalgebra 𝔥 (-H)) ⧸ J) ≃ₗ[ℂ]
          (UniversalEnvelopingAlgebra ℂ (minusculePositiveAlgebra n) ⧸ minusculePositiveRelations n μ),
        (∀ u, q (J.mkQ u) = (minusculePositiveRelations n μ).mkQ
          (TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ e u)) ∧
        ∀ a x, q (a • x) = TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ e a • q x := by
  have hK := minuscule_indexed_relations μ hμ base s hcoord m hm
  intro J
  have hQ := exists_opposite_simple_power_quotient_equiv (n := n) base s hcoord H hpos F hF m
  dsimp only at hQ
  obtain ⟨e, he, q, hq, ha⟩ := hQ
  let k := Submodule.quotEquivOfEq _ _ hK
  refine Exists.intro e (And.intro he ?_)
  refine ⟨q.trans (k.restrictScalars ℂ), ?_, ?_⟩
  · intro u
    exact (congrArg k (hq u)).trans (by rfl)
  · intro a x
    exact (congrArg k (ha a x)).trans (k.map_smul _ _)

end ClassicalFPP.SectionFive
