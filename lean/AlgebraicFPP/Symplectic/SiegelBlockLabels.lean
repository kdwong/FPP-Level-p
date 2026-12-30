import AlgebraicFPP.Symplectic.SiegelBlockSpectrum
import AlgebraicFPP.Symplectic.SiegelBlockSites

/-! Joint multiplicities after the determinant translation. -/

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace ClassicalFPP.SectionFive

namespace SiegelBlocks

variable {p q : ℕ}

/-- The character on the separate general linear factors before
twisting by the n-th power of the determinant. The coordinate order
within a factor is immaterial. -/
def BlockCharacter (d : UnitaryBlockDatum p q) (n : ℕ) (u : Fin p ⊕ Fin q → ℂ) : Prop :=
  ∃ e : d.SplitSlot ≃ (Fin p ⊕ Fin q),
    (∀ i, Sum.elim d.topBlock d.bottomBlock (e i) = i.1) ∧
    ∀ i, u (e i) = (d.leviContent i.1 : ℂ) + (d.splitExponent i : ℂ) - (n : ℂ)

variable (α : Weight p) (β : Weight q)
  {d : UnitaryBlockDatum p q} (hd : d.IsValid)
  (he : d.lowestWeight = quaternionicUnitaryWeight α β)

include hd he in
theorem translated_labels (u : Fin p ⊕ Fin q → ℂ)
    (hu : BlockCharacter d (p + q + 1) u) :
    (cartan d hd (offset p q)).cartan =
      Finset.univ.val.map (fun i ↦ (quaternionicContentCoordinates α β i,
        (u i).re - Rows.centre α β (quaternionicContentCoordinates α β i))) := by
  obtain ⟨e,he₁,he₂⟩ := hu
  let g (i : Fin p ⊕ Fin q) := (quaternionicContentCoordinates α β i,
    (u i).re - Rows.centre α β (quaternionicContentCoordinates α β i))
  have hl (i : d.SplitSlot) : splitLabel d (offset p q) i = g (e i) := by
    unfold g splitLabel
    rw [coordinate α β hd he,he₁,factor_centre α β hd he,he₂]
    refine Prod.ext ?_ ?_
    · rfl
    dsimp only [Prod.snd]
    simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.natCast_re,Complex.one_re,
      Nat.cast_add,Nat.cast_one]
    ring
  rw [spectrum]
  apply Multiset.ext.mpr
  intro x
  rw [count_map,count_map]
  refine Eq.trans ?_ (Equiv.sum_comp e (fun j ↦ if x = g j then (1 : ℕ) else 0))
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hl]

end SiegelBlocks
end ClassicalFPP.SectionFive
