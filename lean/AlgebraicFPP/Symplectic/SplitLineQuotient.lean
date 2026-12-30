import ClassicalFPP.SectionFourSelectedLines

/-! A quotient of the prescribed ordinary quotient retains all its line characters. -/

noncomputable section
open Langlands.HarishChandra

open LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

namespace Retained
set_option maxRecDepth 4096

open CategoryTheory OrdinaryInduction

variable {n : ℕ}
local notation "P" => originalSymplecticCartanPair n

private theorem prescribed_quotient_comp
    {M Y W : Representations.{0} (P).pairCoordinates}
    (hY : Y.IsIrreducible) (q : M ⟶ Y) (hq : Function.Surjective (Representations.linearMap q))
    (h : ComparisonData.IsPrescribedQuotient M W) : ComparisonData.IsPrescribedQuotient Y W := by
  obtain ⟨_,f,hf⟩ := h
  exact ⟨hY, f ≫ q, hq.comp hf⟩

variable {X Y : HC.{0} (splitSymplecticPresentation n).pair}
local notation "M" => ABPTV.inCoordinates (splitSymplecticPresentation n) X
local notation "N" => ABPTV.inCoordinates (splitSymplecticPresentation n) Y

/-- Only the quotient map changes. In particular the choice of the
sign representation and all real exponents are preserved. -/
theorem normalLines_quotient (hY : (N).IsIrreducible)
    (hq : ∃ q : (M) ⟶ (N), Function.Surjective (Representations.linearMap q))
    {η : Fin n → ℤ} {hη : Antitone η} {L : OrdinaryLines}
    (h : NormalLines X η hη L) : NormalLines Y η hη L := by
  obtain ⟨q,hq⟩ := hq
  obtain ⟨s,j,b,hlen,hform,h⟩ := h
  refine ⟨s,j,b,hlen,hform,?_⟩
  by_cases hp : 0 < s
  · rw [dif_pos hp] at h ⊢
    obtain ⟨J,Z,S,ν,hc,hd,hj,hr,hp',hdp,hq',he⟩ := h
    exact ⟨J,Z,S,ν,hc,hd,hj,hr,hp',hdp,prescribed_quotient_comp hY q hq hq',he⟩
  · rw [dif_neg hp] at h ⊢
    obtain ⟨S,ν,hd,hr,hq',he⟩ := h
    exact ⟨S,ν,hd,hr,prescribed_quotient_comp hY q hq hq',he⟩

end Retained

end ClassicalFPP.SectionFour
