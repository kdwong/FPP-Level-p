import ClassicalFPP.SectionFiveQuaternionicCompactCartanComparison
import ClassicalFPP.SectionFiveQuaternionicStandardContentDominance
import ClassicalFPP.SectionFiveQuaternionicCompactPositive

/-! Compact dominance of arbitrary nonnegative antitone quaternionic parameters. -/

noncomputable section

set_option maxHeartbeats 1500000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix

namespace ClassicalFPP.SectionFive

variable {p q : ℕ}
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)

/-- Restriction of a full diagonal parameter to the original two compact factors. -/
theorem originalQuaternionicCompactParameter_factors (a : Fin p ⊕ Fin q → ℝ) :
    originalQuaternionicCompactCartanEquiv p q
        ((originalQuaternionicCartanEquiv p q).symm (quaternionicFullCartanParameter ε hε a)) =
      (symplecticDiagonalParameter (fun i : Fin p ↦ a (.inl i)),
        symplecticDiagonalParameter (fun j : Fin q ↦ a (.inr j))) := by
  let T := (originalQuaternionicCartanEquiv p q).symm
    (quaternionicFullCartanParameter ε hε a)
  have he : originalQuaternionicCartanEquiv p q T =
      quaternionicFullCartanParameter ε hε a :=
    (originalQuaternionicCartanEquiv p q).apply_symm_apply _
  have hc := originalQuaternionicCartanEquiv_coordinates p q T
  have hmap : minusculeCartanEquiv
      (quaternionicFullCartanEquiv ε hε (originalQuaternionicCartanEquiv p q T)) =
      fun i ↦ (a i : ℂ) :=
    (congrArg (fun Z : quaternionicFullCartan ε hε ↦
      minusculeCartanEquiv (quaternionicFullCartanEquiv ε hε Z)) he).trans
        ((congrArg minusculeCartanEquiv
          (quaternionicFullCartanEquiv_parameter ε hε a)).trans
            (symplecticDiagonalParameter_coordinates a))
  have hcoord := hmap.symm.trans hc
  apply Prod.ext
  · apply (minusculeCartanEquiv (I := Fin p)).injective
    rw [symplecticDiagonalParameter_coordinates]
    funext i
    exact (congrFun hcoord (.inl i)).symm
  · apply (minusculeCartanEquiv (I := Fin q)).injective
    rw [symplecticDiagonalParameter_coordinates]
    funext i
    exact (congrFun hcoord (.inr i)).symm

private theorem compactElement_dominant_of_factors
    (a : Fin p ⊕ Fin q → ℝ)
    (z : originalQuaternionicCompactCartan p q)
    (hz : originalQuaternionicCompactCartanEquiv p q z =
      (symplecticDiagonalParameter (fun i : Fin p ↦ a (.inl i)),
        symplecticDiagonalParameter (fun j : Fin q ↦ a (.inr j))))
    (hl : Antitone (fun i : Fin p ↦ a (.inl i)))
    (hr : Antitone (fun j : Fin q ↦ a (.inr j))) (hp : ∀ i, 0 ≤ a i)
    (γ : (originalQuaternionicCompactCartan p q).root)
    (hγ : 0 < (γ.1 (originalQuaternionicStandardPositiveElement p q)).re) :
    0 ≤ (γ.1 z).re := by
  obtain ⟨r, rfl⟩ := (originalQuaternionicCompactRootEquiv p q).surjective γ
  cases r with
  | inl ρ =>
    rw [originalQuaternionicCompactRoot_inl_apply] at hγ ⊢
    have hs : (originalQuaternionicCompactCartanEquiv p q
        (originalQuaternionicStandardPositiveElement p q)).1 = minusculeStandardPositiveElement p :=
      congrArg Prod.fst ((originalQuaternionicCompactCartanEquiv p q).apply_symm_apply _)
    have hf := congrArg Prod.fst hz
    rw [hs] at hγ
    rw [hf]
    exact minusculeStandardPositive_dominates_antitone p _ hl
      (fun i ↦ hp (.inl i)) ρ hγ
  | inr ρ =>
    rw [originalQuaternionicCompactRoot_inr_apply] at hγ ⊢
    have hs : (originalQuaternionicCompactCartanEquiv p q
        (originalQuaternionicStandardPositiveElement p q)).2 = minusculeStandardPositiveElement q :=
      congrArg Prod.snd ((originalQuaternionicCompactCartanEquiv p q).apply_symm_apply _)
    have hf := congrArg Prod.snd hz
    rw [hs] at hγ
    rw [hf]
    exact minusculeStandardPositive_dominates_antitone q _ hr
      (fun j ↦ hp (.inr j)) ρ hγ

/-- Every nonnegative antitone parameter is dominant for the fixed compact positive roots. -/
theorem originalQuaternionicCompactParameter_dominant
    (a : Fin p ⊕ Fin q → ℝ)
    (hl : Antitone (fun i : Fin p ↦ a (.inl i)))
    (hr : Antitone (fun j : Fin q ↦ a (.inr j))) (hp : ∀ i, 0 ≤ a i)
    (γ : (originalQuaternionicCompactCartan p q).root)
    (hγ : 0 < (γ.1 (originalQuaternionicStandardPositiveElement p q)).re) :
    0 ≤ (γ.1 ((originalQuaternionicCartanEquiv p q).symm
      (quaternionicFullCartanParameter ε hε a))).re :=
  compactElement_dominant_of_factors a _ (originalQuaternionicCompactParameter_factors a)
    hl hr hp γ hγ

end ClassicalFPP.SectionFive
