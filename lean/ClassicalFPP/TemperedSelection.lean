import SharedGK.Modules.Basic
import ClassicalFPP.LanglandsImageSigns
import ClassicalFPP.CoinducedSections
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Tactic

noncomputable section

open Representation Langlands.RealCoveringGroups
open scoped DirectSum BigOperators

namespace ClassicalFPP

variable {K U I : Type*} [Group K] [AddCommGroup U] [Module ℂ U]
  [Fintype I] [DecidableEq I] {V : I → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

/-- Compact multiplicities of a finite sum are the sum of the compact
multiplicities of its summands. -/
def finiteSumMultiplicityEquiv (τ : Representation ℂ K U)
    (ρ : ∀ i, Representation ℂ K (V i)) :
    (τ.IntertwiningMap (Representation.directSum ρ)) ≃ₗ[ℂ] (∀ i, τ.IntertwiningMap (ρ i)) := by
  let E := DirectSum.linearEquivFunOnFintype ℂ I V
  have hev (v : ∀ i, V i) (i : I) : E.symm v i = v i := congrFun (E.apply_symm_apply v) i
  exact
    { toFun := fun f i ↦ ⟨(DirectSum.component ℂ I V i).comp f.toLinearMap,
        fun k ↦ LinearMap.ext fun u ↦ congrArg (fun v : ⨁ i, V i ↦ v i) (f.isIntertwining _ _ k u)⟩
      invFun := fun f ↦ ⟨E.symm.toLinearMap.comp (LinearMap.pi fun i ↦ (f i).toLinearMap),
        fun k ↦ LinearMap.ext fun u ↦ by
          apply DFinsupp.ext
          intro i
          change E.symm (fun i ↦ f i (τ k u)) i = ρ i k (E.symm (fun i ↦ f i u) i)
          rw [hev, hev]
          exact (f i).isIntertwining _ _ k u⟩
      left_inv := fun f ↦ IntertwiningMap.ext (LinearMap.ext fun u ↦ E.symm_apply_apply (f u))
      right_inv := fun f ↦ funext fun i ↦ IntertwiningMap.ext (LinearMap.ext fun u ↦ hev (fun j ↦ f j u) i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- Multiplicity one chooses exactly one summand contributing the lowest
type, as in Lemma 3.10. -/
theorem existsUnique_tempered_summand_of_multiplicity_one
    (τ : Representation ℂ K U) (ρ : ∀ i, Representation ℂ K (V i))
    [∀ i, FiniteDimensional ℂ (τ.IntertwiningMap (ρ i))]
    (h : Module.finrank ℂ (τ.IntertwiningMap (Representation.directSum ρ)) = 1) :
    ∃! i, Occurs τ (ρ i) := by
  have hs : (∑ i, Module.finrank ℂ (τ.IntertwiningMap (ρ i))) = 1 := by
    rw [← Module.finrank_pi_fintype, ← (finiteSumMultiplicityEquiv τ ρ).finrank_eq]
    exact h
  have ho (i : I) : Occurs τ (ρ i) ↔ 0 < Module.finrank ℂ (τ.IntertwiningMap (ρ i)) := by
    change (∃ f : τ.IntertwiningMap (ρ i), f ≠ 0) ↔ _
    exact Module.finrank_pos_iff_exists_ne_zero.symm
  obtain ⟨i, _, hi⟩ := Finset.sum_pos_iff.mp (show 0 < ∑ i, Module.finrank ℂ (τ.IntertwiningMap (ρ i)) by omega)
  refine ⟨i, (ho i).mpr hi, fun j hj ↦ ?_⟩
  by_contra hji
  have hj' := (ho j).mp hj
  have he := Finset.sum_erase_add Finset.univ
    (fun i ↦ Module.finrank ℂ (τ.IntertwiningMap (ρ i))) (Finset.mem_univ i)
  have hl := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (Module.finrank ℂ (τ.IntertwiningMap (ρ j))))
    (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
  omega

/-- The full lowest-type space lies in the unique selected summand. -/
theorem isotypic_in_selected_tempered_summand
    (τ : Representation ℂ K U) (ρ : ∀ i, Representation ℂ K (V i))
    [∀ i, FiniteDimensional ℂ (τ.IntertwiningMap (ρ i))]
    (h : Module.finrank ℂ (τ.IntertwiningMap (Representation.directSum ρ)) = 1) :
    ∃ i, Occurs τ (ρ i) ∧ ∀ x ∈ isotypic τ (Representation.directSum ρ),
      ∃ u : V i, DirectSum.lof ℂ I V i u = x := by
  obtain ⟨i, hi, huniq⟩ := existsUnique_tempered_summand_of_multiplicity_one τ ρ h
  refine ⟨i, hi, fun x hx ↦ ?_⟩
  have hz (k : I) (hki : k ≠ i) : x k = 0 := by
    let pr : (Representation.directSum ρ).IntertwiningMap (ρ k) :=
      ⟨DirectSum.component ℂ I V k, fun _ ↦ rfl⟩
    have hp := intertwiner_mem_isotypic τ pr hx
    rw [isotypic_eq_bot_of_absent (fun hk ↦ hki (huniq k hk))] at hp
    exact hp
  refine ⟨x i, ?_⟩
  apply DFinsupp.ext
  intro k
  by_cases hk : k = i
  · subst k
    exact DirectSum.lof_apply ℂ i (x i)
  · simpa [DirectSum.lof_eq_of, DirectSum.of_apply, Ne.symm hk] using (hz k hk).symm

/-- Frobenius reciprocity gives the same unique selection in the actual
smooth compact-finite induction from a finite sum of inducing data. -/
theorem existsUnique_compactInduced_tempered_summand
    {C E H : Type*} [Group C] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {IK : ModelWithCorners ℝ E H}
    [TopologicalSpace K] [ChartedSpace H K] [FiniteDimensional ℂ U]
    (i : C →* K) (τ : Representation ℂ K U)
    (hτ : IsSmoothFiniteRepresentation (I := IK) inferInstance τ)
    (ρ : ∀ j, Representation ℂ C (V j))
    [∀ j, FiniteDimensional ℂ (IntertwiningMap (τ.comp i) (ρ j))]
    (h : Module.finrank ℂ (τ.IntertwiningMap
      (smoothLocallyFinitePart IK (coind i (Representation.directSum ρ))).toRepresentation) = 1) :
    ∃! j, Occurs τ (smoothLocallyFinitePart IK (coind i (ρ j))).toRepresentation := by
  let : AddCommGroup (smoothLocallyFinitePart IK (coind i (Representation.directSum ρ))).toSubmodule :=
    Submodule.addCommGroup (R := ℂ) _
  let e := smoothCompactCoinducedIntertwiningEquiv i τ (Representation.directSum ρ) inferInstance hτ
  obtain ⟨j, hj, hu⟩ := existsUnique_tempered_summand_of_multiplicity_one (τ.comp i) ρ
    (e.finrank_eq.symm.trans h)
  have he (j : I) : Occurs τ (smoothLocallyFinitePart IK (coind i (ρ j))).toRepresentation ↔
      Occurs (τ.comp i) (ρ j) := by
    let : AddCommGroup (smoothLocallyFinitePart IK (coind i (ρ j))).toSubmodule :=
      Submodule.addCommGroup (R := ℂ) _
    let e := smoothCompactCoinducedIntertwiningEquiv i τ (ρ j) inferInstance hτ
    constructor
    · rintro ⟨f, hf⟩
      exact ⟨e f, fun hz ↦ hf (e.injective (hz.trans (map_zero e).symm))⟩
    · rintro ⟨f, hf⟩
      exact ⟨e.symm f, fun hz ↦ hf (e.symm.injective (hz.trans (map_zero e.symm).symm))⟩
  exact ⟨j, (he j).mpr hj, fun k hk ↦ hu k ((he k).mp hk)⟩

end ClassicalFPP
