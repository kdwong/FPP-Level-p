import AlgebraicFPP.UnitaryBoundaryTheorem
import AlgebraicFPP.UnitaryStandardReversal
import AlgebraicFPP.UnitaryStandardDuality

/-! Theorems 3.1 and 3.2 from the standard unitary realization. -/
noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule UnitarySection UnitaryMatrixCoordinates.BlockInductionCoordinates
namespace UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q}
open UnitaryBlockDatum UnitaryRows

theorem rectangle_of_standard (std : C.IsStandard) : F.RectangularDirectionsStatement := by
  intro d k H ℓ h hd one shape _ _ hp gap lo hi
  have both (r : Bool) : ∃ i j, F.DirectionalWitness d H (direction r) i j := by
    have ok : Fits (d.block k) r := Or.inl shape
    obtain ⟨i,j,_,_,neg⟩ := balanced_at_ends std hd hp ok
      (d.free_single one (paired_of_fits (hd.1 k) ok) r)
      (d.interior_exponents hd gap lo hi)
    exact ⟨i,j,neg⟩
  exact ⟨both true,both false⟩

theorem semispherical_of_standard (std : C.IsStandard) : F.SemisphericalDirectionStatement := by
  intro d a b ε H ℓ h hd hc first last semi hn hl hp gap low hit
  have free := d.lower_at_first hd (paired_of_reaches hit) first ε
  obtain ⟨s, t, i, j, _, _, _, _, _, strict, neg⟩ :=
    prescribed_of_standard std d a ε H ℓ h hd hc hn hl hp gap low hit free
  refine ⟨i, j, neg, ?_⟩
  cases ε <;> exact d.end_of_constant_row first last semi strict

theorem fundamental_of_standard (std : C.IsStandard) : F.FundamentalGapStatement := by
  rintro d H ℓ h hd hc hn hl hp ⟨width, left, right, avoid⟩
  have gap : d.AvoidsGap ℓ h := ⟨width, avoid⟩
  rcases d.center_cases hd hc width with ⟨k, lo, hi⟩ | low | high
  · obtain ⟨_, ε, i, j, _, _, _, _, _, _, neg⟩ :=
      interior_of_standard std d k H ℓ h hd hc hn hl hp gap lo hi
    exact ⟨ε, i, j, neg⟩
  · obtain ⟨_, _, ε, i, j, _, _, _, _, _, neg⟩ :=
      exterior_of_standard std d H ℓ h hd hc hn hl hp gap low (d.reaches_of_mem hd width low right)
    exact ⟨ε, i, j, neg⟩
  · obtain ⟨H', ⟨hn', hl', hp'⟩, dual⟩ := dual_forms_of_standard std d hd H ⟨hn, hl, hp⟩
    obtain ⟨valid, chain, gap', low', mem⟩ := d.dual_gap hd hc gap high left
    obtain ⟨_, _, ε, i, j, _, _, _, _, strict, neg⟩ :=
      exterior_of_standard std d.dual H' (-h) (-ℓ) valid chain hn' hl' hp' gap' low'
        (d.dual.reaches_of_mem valid gap'.1 low' mem)
    refine ⟨opposite ε, i.rev, j.rev, ?_, ?_⟩
    · let μ := d.lowestWeight.shift (opposite ε) i.rev j.rev
      have dualNeg : F.NegativeOn d.dual H' (contragredient μ) := by
        unfold μ
        rw [dual_shift, ← d.dual_lowest, opposite_opposite, Fin.rev_rev, Fin.rev_rev]
        exact neg.1
      obtain ⟨hτ, v, hv, lt⟩ := dualNeg
      obtain ⟨hμ, w, hw, eq⟩ := dual μ hτ v hv
      exact ⟨hμ, w, hw, eq.trans_lt lt⟩
    · exact C.directional_pieri std.1.1 std.2.1 _ hd.2.2.2.2.2.2 _ _ _ (d.strict_of_dual strict)

/-- All four assertions for the chosen realization in Theorem 3.1. -/
theorem theorem31_of_standard (std : C.IsStandard) : F.Theorem31Statement :=
  ⟨fundamental_of_standard std,rectangle_of_standard std,semispherical_of_standard std,
    fun _ k hd hk ↦ reversed_iso_iff_nonzero std hd k hk⟩

end UnitaryMatrixCoordinates

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  (P : GKCoordinates (ℂ ⊗[ℝ] A) g) [P.Presentation] (p q : ℕ)

theorem standardUnitaryTheorem31_direct :
    StandardUnitaryTheorem31Statement (p := p) (q := q) P :=
  fun _ _ std ↦ UnitaryMatrixCoordinates.theorem31_of_standard std

theorem standardUnitaryTheorem32_direct :
    StandardUnitaryTheorem32Statement (p := p) (q := q) P :=
  fun _ _ std ↦ UnitaryMatrixCoordinates.theorem32_of_standard std

end ClassicalFPP
