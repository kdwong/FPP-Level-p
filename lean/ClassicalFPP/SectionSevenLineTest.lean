import ClassicalFPP.SectionSevenRestriction
import ClassicalFPP.SectionSevenSignFibre
import ClassicalFPP.SectionSevenLineContraction

/-! Compact Frobenius restriction and detection for Lemma 7.1. -/

noncomputable section
open Representation Module
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven

variable {c d : ℕ} {I : Finset (Fin c)}
  {A K M Z : Type} [Group K] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup Z] [Module ℂ Z]
  {α : Representation ℂ K A} {ρ : Representation ℂ K Z}
  {C : Restriction α ρ} {μ : Representation ℂ K M}
  {ι : Type*} {n : ι → ℕ} {τ : ∀ i, Representation ℂ K (Fin (n i) → ℂ)}
  {allowed : ι → Prop}

/-- The restriction to the residual spin and the independent
coordinate identifications in the defining tensor. Evaluation at the
identity determines all inducing coefficients. -/
inductive LineTest (d : ℕ) (I : Finset (Fin c)) (C : Restriction α ρ)
    (μ : Representation ℂ K M) (τ : ∀ i, Representation ℂ K (Fin (n i) → ℂ))
    (allowed : ι → Prop) : Prop where
  | mk {W H E X X' Y : Type} [Group H] [AddCommGroup W] [Module ℂ W]
      [FiniteDimensional ℂ W] [AddCommGroup E] [Module ℂ E] [AddCommGroup X] [Module ℂ X]
      [AddCommGroup X'] [Module ℂ X'] [AddCommGroup Y] [Module ℂ Y]
      {β : Representation ℂ (Signs c) W} (axis : AxisSpin d β)
      (B : SignFibre β (μ.IntertwiningMap ρ))
      (restricts : ∀ m, B.coefficient m = 0 → ∀ f, C.fibre m f = 0)
      {p : H →* K} {σ : Representation ℂ K (X' ⊗[ℂ] ((Fin c → ℂ) ⊗[ℂ] Y))}
      (D : Contraction p α.dual μ.dual σ E (Fin c → ℂ) X Y)
      (L : LineContraction D I C.ζ)
      (types : ∀ w, w ≠ 0 → ∃ i, allowed i ∧ ∃ q : σ.IntertwiningMap (τ i).dual, q w ≠ 0)

/-- On the source, multiplicity one and a nonzero projected
differential on one of the allowed types follow together. -/
theorem LineTest.detect [FiniteDimensional ℂ A] [FiniteDimensional ℂ M] (T : LineTest d I C μ τ allowed)
    (hi : I.Nonempty) (m : μ.IntertwiningMap ρ) (hm : m ≠ 0) :
    finrank ℂ (μ.IntertwiningMap ρ) = 1 ∧
      ∃ i, allowed i ∧ ∃ x : isotypic (τ i) (α.tprod μ),
        C.ev (C.derivativeMap m x) ≠ 0 := by
  cases T with
  | mk axis B restricts D L types =>
    let : Nontrivial (μ.IntertwiningMap ρ) := ⟨m, 0, hm⟩
    have he : Function.Injective B.coefficient := by
      apply (injective_iff_map_eq_zero _).mpr
      intro a ha
      by_contra hn
      obtain ⟨f, hf⟩ := C.fibre_nonzero a hn
      exact hf (restricts a ha f)
    obtain ⟨f, hf⟩ := C.fibre_nonzero m hm
    obtain ⟨i, ha, q, hq⟩ := types _ (L.detects hi hf)
    exact ⟨B.multiplicity_one axis he, i, ha, C.detects m (τ i) D.intertwiner f q hq⟩

end ClassicalFPP.SectionSeven
