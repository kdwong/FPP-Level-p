import ClassicalFPP.SectionTenIntegral

/-! A regular finite mean transports linear reductivity. -/
noncomputable section
open WithConv
open scoped TensorProduct RingTheory.LinearMap
namespace ClassicalFPP.SectionTen
open RationalComodule CompactHecke ABPTV
set_option maxHeartbeats 900000

variable {B B' : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing B'] [HopfAlgebra ℂ B']

theorem reductive_of_regular_mean (hB : AlgebraicPointsSeparate B)
    (hB' : AlgebraicPointsSeparate B') (p : Points B' →* Points B)
    (hp : Function.Surjective p) {ι : Type} [Fintype ι] [Nonempty ι] (y : ι → Points B')
    (h : ∀ a : B', ∃ b : B, ∀ x : Points B', (p x).ofConv b = (Fintype.card ι : ℂ)⁻¹ •
      ∑ i, (x * y i).ofConv a)
    (hb : IsLinearlyReductive.{0} B) : IsLinearlyReductive.{0} B' := by
  choose T hT using h
  have ext {a b : B} (e : ∀ x, (p x).ofConv a = (p x).ofConv b) : a = b := by
    apply hB
    intro k
    obtain ⟨x,hx⟩ := hp (toConv k)
    simpa only [hx, ofConv_toConv] using e x
  let t : B' →ₗ[ℂ] B :=
    { toFun := T
      map_add' := fun a b ↦ ext (fun x ↦ by
        rw [hT,map_add,hT,hT]
        simp only [map_add, Finset.sum_add_distrib, smul_add])
      map_smul' := fun z a ↦ ext (fun x ↦ by
        change (p x).ofConv (T (z • a)) = (p x).ofConv (z • T a)
        rw [hT,map_smul,hT]
        simp only [map_smul, ← Finset.smul_sum, smul_comm z]) }
  have ht (x : Points B') (a : B') : (p x).ofConv (t a) = _ := hT a x
  refine reductive_of_mean hB hB' p t (ext fun x ↦ ?_) (fun k a ↦ ext fun x ↦ ?_) hb
  · have hn : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [ht]
    simp only [map_one, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
      inv_smul_smul₀ hn]
  rw [ht, leftTranslate_eval, ← map_mul, ht]
  simp only [leftTranslate_eval, mul_assoc]

end ClassicalFPP.SectionTen
