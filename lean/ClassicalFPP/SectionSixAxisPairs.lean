import ClassicalFPP.SectionSixAxisExterior
import Mathlib.Analysis.Complex.Basic

/-! Passing from real exterior basis vectors to mutually orthogonal isotropic vectors. -/

noncomputable section
open Module Function
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 2048

namespace ClassicalFPP.SectionSix
variable {ι V W : Type} [Fintype ι] [DecidableEq ι]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- A multilinear expression nonzero on the averages of finitely
many pairs of vectors is nonzero on some choice of the endpoints. -/
theorem choose_signs (M : MultilinearMap ℂ (fun _ : ι ↦ V) W)
    (v y : ι → V) (h : M v ≠ 0) :
    ∃ s : ι → Bool, M (fun i ↦ if s i then v i + y i else v i - y i) ≠ 0 := by
  have hall (S : Finset ι) : ∃ w : ι → V, M w ≠ 0 ∧
      (∀ i ∈ S, w i = v i + y i ∨ w i = v i - y i) ∧ ∀ i ∉ S, w i = v i := by
    induction S using Finset.induction_on with
    | empty => exact ⟨v, h, by simp, fun _ _ ↦ rfl⟩
    | @insert i S hi ih =>
      obtain ⟨w, hw, hs, ht⟩ := ih
      let L := M.toLinearMap w i
      have hn : L (v i) ≠ 0 := by
        rw [← ht i hi, show L (w i) = M w by simp [L]]
        exact hw
      have hpair : ∃ z : V, L z ≠ 0 ∧ (z = v i + y i ∨ z = v i - y i) := by
        by_cases he : L (v i + y i) = 0
        · refine ⟨_, ?_, Or.inr rfl⟩
          intro he'
          rw [map_add] at he
          rw [map_sub, sub_eq_zero] at he'
          rw [← he', ← two_smul ℂ] at he
          exact (smul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hn) he
        exact ⟨_, he, Or.inl rfl⟩
      obtain ⟨z, hz, he⟩ := hpair
      refine ⟨update w i z, hz, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hmem
        · simpa using he
        · rw [update_of_ne (by rintro rfl; exact hi hmem)]
          exact hs j hmem
      · intro j hj
        simp only [Finset.mem_insert, not_or] at hj
        rw [update_of_ne hj.1, ht _ hj.2]
  obtain ⟨w, hw, hs, _⟩ := hall Finset.univ
  let s := fun i ↦ decide (w i = v i + y i)
  have he : (fun i ↦ if s i then v i + y i else v i - y i) = w := by
    funext i
    simp only [s, decide_eq_true_eq]
    split_ifs with h
    · exact h.symm
    exact ((hs i (Finset.mem_univ _)).resolve_left h).symm
  exact ⟨s, by rw [he]; exact hw⟩

/-- The left axes are those of a real exterior basis element. The
right axes enumerate its entire complement. -/
structure AxisPairs (f n : ℕ) where
  left : Fin n ↪ Fin f
  right : Fin (f - n) ↪ Fin f
  disjoint : ∀ i j, left i ≠ right j

namespace AxisPairs
variable {f n : ℕ}

def ofSubset (S : Set.powersetCard (Fin f) n) : AxisPairs f n where
  left := (Set.powersetCard.ofFinEmbEquiv.symm S).toEmbedding
  right := (S.valᶜ.orderEmbOfFin (show S.valᶜ.card = f - n by
    rw [Finset.card_compl, Fintype.card_fin, S.prop])).toEmbedding
  disjoint := by
    intro i j he
    have hl := Finset.orderEmbOfFin_mem S.val S.prop i
    have hr := Finset.orderEmbOfFin_mem S.valᶜ (show S.valᶜ.card = f - n by
      rw [Finset.card_compl, Fintype.card_fin, S.prop]) j
    exact Finset.mem_compl.mp hr (he ▸ hl)

variable (P : AxisPairs f n)

def initial (i : Fin n) : Fin f → ℂ := Pi.basisFun ℂ _ (P.left i)

def companion (i : Fin n) : Fin f → ℂ :=
  if h : i.val < f - n then Complex.I • Pi.basisFun ℂ _ (P.right ⟨i.val, h⟩) else 0

def vectors (s : Fin n → Bool) (i : Fin n) : Fin f → ℂ :=
  if s i then P.initial i + P.companion i else P.initial i - P.companion i

/-- Extraction of a signed column from any nonzero linear image of
an exterior power, allowing the final unpaired axis in odd dimension. -/
theorem exists_signed (F : (⋀[ℂ]^n (Fin f → ℂ)) →ₗ[ℂ] W)
    (hF : F ≠ 0) :
    ∃ (P : AxisPairs f n) (s : Fin n → Bool), F (exteriorPower.ιMulti ℂ n (P.vectors s)) ≠ 0 := by
  obtain ⟨S, hS⟩ : ∃ S, F (axisExteriorBasis n S) ≠ 0 := by
    by_contra! hn
    exact hF ((axisExteriorBasis n).ext fun S ↦ hn S)
  let P := ofSubset S
  let M := F.compMultilinearMap (exteriorPower.ιMulti ℂ n).toMultilinearMap
  have h : M P.initial ≠ 0 := by
    rw [axisExteriorBasis, exteriorPower.basis_apply] at hS
    exact hS
  obtain ⟨s, hs⟩ := choose_signs M P.initial P.companion h
  exact ⟨P, s, hs⟩

end AxisPairs
end ClassicalFPP.SectionSix
