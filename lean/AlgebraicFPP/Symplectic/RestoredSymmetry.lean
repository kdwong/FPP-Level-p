import AlgebraicFPP.SymmetricPlanes
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring

/-! Symmetry on every content fibre after restoration of the radical half-sum. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 490000

namespace ClassicalFPP.SectionSix.SymmetricDifferences

variable {I : Type*} [Fintype I] (c u : I → ℝ)

theorem of_fibre_permutations
    (h : ∀ x : ℝ, ∀ (n : ℕ) [Nonempty (Fin n)],
      ∀ e : Fin n ≃ {i // c i = x}, ∃ σ : Equiv.Perm (Fin n),
        ∀ i, u (e (σ i)).val = -u (e i).val) :
    SymmetricDifferences c u := by
  intro F _
  have hr (i : I) (hi : i ∈ Finset.univ) : c i ∈ Finset.univ.image c :=
    Finset.mem_image.mpr ⟨i,hi,rfl⟩
  rw [← Finset.sum_fiberwise_of_maps_to hr (fun i ↦ F (c i) (u i)),
      ← Finset.sum_fiberwise_of_maps_to hr (fun i ↦ F (c i) (-u i))]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  let J := {i // c i = x}
  let n := Fintype.card J
  let e : Fin n ≃ J := (Fintype.equivFin J).symm
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hx
  letI : Nonempty (Fin n) := ⟨e.symm ⟨i,hi⟩⟩
  obtain ⟨σ,hσ⟩ := h x n e
  let S := Finset.univ.filter (fun i ↦ c i = x)
  have hs : ∀ i, i ∈ S ↔ c i = x := by simp [S]
  have sum (G : I → ℕ) : ∑ i ∈ S, G i = ∑ j, G (e j).val := by
    rw [Finset.sum_subtype S hs]
    exact (Equiv.sum_comp e (fun k ↦ G k.val)).symm
  rw [sum (fun i ↦ F (c i) (u i)),sum (fun i ↦ F (c i) (-u i)),
    ← Equiv.sum_comp σ (fun j ↦ F (c (e j).val) (u (e j).val))]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hσ,(e j).property,(e (σ j)).property]

theorem restored (t r : I → ℂ) (m : ℝ → ℝ)
    (hc : ∀ i, (r i).re = c i - m (c i))
    (h : ∀ x : ℝ, ∀ (n : ℕ) [Nonempty (Fin n)],
      ∀ e : Fin n ≃ {i // c i = x}, ∃ σ : Equiv.Perm (Fin n),
        ∀ i, t (e (σ i)).val = 2 * (m x : ℂ) - t (e i).val) :
    SymmetricDifferences c (fun i ↦ (t i + r i).re - c i) := by
  apply of_fibre_permutations
  intro x n hn e
  obtain ⟨σ,hσ⟩ := h x n e
  refine ⟨σ,fun i ↦ ?_⟩
  simp only [hσ,Complex.add_re,Complex.sub_re,hc,(e i).property,(e (σ i)).property,
    two_mul,Complex.ofReal_re]
  ring

end ClassicalFPP.SectionSix.SymmetricDifferences
