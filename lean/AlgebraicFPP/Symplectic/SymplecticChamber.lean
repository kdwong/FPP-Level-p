import ClassicalFPP.SectionFiveQuaternionicStandardContentDominance
import ClassicalFPP.SectionFiveMinusculeRootCoordinates
import ClassicalFPP.SectionFiveQuaternionicCompactCartanComparison

/-! Strictly decreasing positive diagonal entries define the standard
compact chamber of each symplectic factor. -/

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.SectionFour
set_option autoImplicit false
set_option maxHeartbeats 980000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing

variable {r : ℕ} (a : Fin r → ℝ) (ha : StrictAnti a) (hp : ∀ i, 0 < a i)
local notation "H" => minusculeCartan (I := Fin r)

include ha hp in
theorem strict_diagonal_regular (γ : (H).root) :
    (γ.1 (symplecticDiagonalParameter a)).re ≠ 0 := by
  obtain ⟨s,t,hst,hγ⟩ := minuscule_root_signed_coordinates γ
  have he : (fun i ↦ (symplecticDiagonalParameter a).val.val (.inl i) (.inl i)) =
      fun i ↦ (a i : ℂ) := symplecticDiagonalParameter_coordinates a
  rw [hγ,he,Complex.sub_re,ne_eq,sub_eq_zero]
  refine mt ?_ hst
  cases s with
  | inl i =>
    cases t with
    | inl j => exact fun h ↦ congrArg Sum.inl (ha.injective h)
    | inr j =>
      simp only [nativeSignedDiagonal,Sum.elim_inl,Sum.elim_inr,Complex.neg_re,Complex.ofReal_re]
      intro h
      exfalso
      linarith [hp i,hp j]
  | inr i =>
    cases t with
    | inl j =>
      simp only [nativeSignedDiagonal,Sum.elim_inl,Sum.elim_inr,Complex.neg_re,Complex.ofReal_re]
      intro h
      exfalso
      linarith [hp i,hp j]
    | inr j =>
      simp only [nativeSignedDiagonal,Sum.elim_inr,Complex.neg_re,Complex.ofReal_re,neg_inj]
      exact fun h ↦ congrArg Sum.inr (ha.injective h)

include ha hp in
theorem strict_diagonal_positive :
    positiveRootSubalgebra H (symplecticDiagonalParameter a) =
      positiveRootSubalgebra H (minusculeStandardPositiveElement r) := by
  apply (positiveRootSubalgebra_eq_iff_root_signs H _ _).mpr
  have pos (γ : (H).root) (hγ : 0 < (γ.1 (minusculeStandardPositiveElement r)).re) :
      0 < (γ.1 (symplecticDiagonalParameter a)).re :=
    lt_of_le_of_ne (minusculeStandardPositive_dominates_antitone r a ha.antitone
      (fun i ↦ (hp i).le) γ hγ) (strict_diagonal_regular a ha hp γ).symm
  intro γ
  refine ⟨?_,pos γ⟩
  intro hγ
  by_contra hn
  have hlt := lt_of_le_of_ne (le_of_not_gt hn) (minusculeStandardPositiveElement_regular r γ)
  let η : (H).root := (IsKilling.rootSystem H).reflectionPerm γ γ
  have hroot : (η.1 : Module.Dual ℂ H) = -γ.1 :=
    (IsKilling.rootSystem H).root_eq_neg_iff.mpr rfl
  have hneg : 0 < (η.1 (minusculeStandardPositiveElement r)).re := by
    change 0 < ((η.1 : Module.Dual ℂ H) _).re
    rw [hroot,LinearMap.neg_apply,Complex.neg_re]
    exact neg_pos.mpr hlt
  have hz := pos η hneg
  change 0 < ((η.1 : Module.Dual ℂ H) (symplecticDiagonalParameter a)).re at hz
  rw [hroot,LinearMap.neg_apply,Complex.neg_re] at hz
  exact (not_lt_of_ge hγ.le) (neg_pos.mp hz)

end ClassicalFPP.SectionFive
