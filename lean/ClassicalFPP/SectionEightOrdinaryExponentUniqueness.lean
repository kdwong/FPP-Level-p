import ClassicalFPP.SectionEightCharacterSpectrum
import ClassicalFPP.SectionEightExponentRecovery

/-! The central character determines the ordered reduced-norm
exponents, even on singular walls and for either sign of the twist. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.DiagonalChamber
open SectionSix Exponents

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {D : CompactWeightData P} {n : ℕ} [Nontrivial (Fin n)]
  {C : StarCoordinates D n} {z : Fin n → ℝ}
  (T : DiagonalChamber C z) {r δ : ℕ} (hd : n = 2*(r+1)+δ)
  {x y : Fin (r+1) → ℝ}

theorem ordinary_exponents_unique (hδ : δ ≤ 1) {s t : ℝ} (hst : |s| = |t|)
    (hx : Antitone x) (hxn : ∀ i, 0 ≤ x i)
    (hy : Antitone y) (hyn : ∀ i, 0 ≤ y i)
    (hc : T.ordinaryCartan.centralCharacter (T.ordinaryParameter hd (s:ℂ) x) =
      T.ordinaryCartan.centralCharacter (T.ordinaryParameter hd (t:ℂ) y)) :
    x = y := by
  obtain ⟨e,he⟩ := T.ordinary_spectrum_of_character hd hδ s x hxn
    (T.ordinaryParameter hd (t:ℂ) y) hc
  exact eq_of_entries hst hx hxn hy hyn
    (fun i ↦ |(T.basis.repr (T.ordinaryParameter hd (t:ℂ) y) i).re|)
    e (residualOrdering hd) he (T.ordinary_absolute_spectrum hd hδ y t hyn)

theorem ordinary_exponents_injective (hδ : δ ≤ 1) (t : ℤ)
    (hx : Antitone x) (hxn : ∀ i, 0 ≤ x i)
    (hy : Antitone y) (hyn : ∀ i, 0 ≤ y i)
    (hc : T.ordinaryCartan.centralCharacter (T.ordinaryParameter hd ((t:ℂ)/2) x) =
      T.ordinaryCartan.centralCharacter (T.ordinaryParameter hd ((t:ℂ)/2) y)) :
    x = y := by
  apply T.ordinary_exponents_unique hd hδ (s := (t:ℝ)/2) rfl hx hxn hy hyn
  push_cast
  exact hc

end ClassicalFPP.SectionEight.DiagonalChamber
