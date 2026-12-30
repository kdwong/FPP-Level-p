import ClassicalFPP.SectionEightOrdinarySpectrum
import ClassicalFPP.PairedWeylCoordinates

/-! The ordinary spectrum on any representative of the infinitesimal character. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.DiagonalChamber

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P}
  {n r δ : ℕ} {C : StarCoordinates D n} {x : Fin n → ℝ} (T : DiagonalChamber C x)
local notation "𝔤" => ℂ ⊗[ℝ] g
open StarCoordinates SectionSix

/-- Equality of central characters transports the complete labelled
spectrum, including the multiplicities at singular parameters. -/
theorem ordinary_spectrum_of_character (hd : n = 2*(r+1) + δ) (hδ : δ ≤ 1)
    (u : ℝ) (ξ : Fin (r+1) → ℝ) (hn : ∀ j, 0 ≤ ξ j)
    (ψ : Module.Dual ℂ T.cartan.h)
    (hχ : T.ordinaryCartan.centralCharacter (T.ordinaryParameter hd (u:ℂ) ξ) =
      T.ordinaryCartan.centralCharacter ψ) :
    ∃ e : Fin (r+1) ⊕ (Fin (r+1) ⊕ Fin δ) ≃ Fin n,
      ∀ k, |(T.basis.repr ψ (e k)).re| = SectionEight.entry ξ δ u k := by
  obtain ⟨w,hw⟩ := (T.ordinaryCartan.centralCharacter_eq_iff _ _).mp hχ
  obtain ⟨σ,hσ⟩ := typeD_weyl_coordinates T.ordinaryCartan.rootSystem T.basis T.root_range w ψ
  refine ⟨(residualOrdering hd).trans σ,fun k ↦ ?_⟩
  have h := T.ordinary_absolute_spectrum hd hδ ξ u hn k
  rw [hw] at h
  rcases hσ (residualOrdering hd k) with he|he
  · exact (congrArg (fun z : ℂ ↦ |z.re|) he.symm).trans h
  have h' := (congrArg (fun z : ℂ ↦ |z.re|) he.symm).trans h
  simp only [Complex.neg_re,abs_neg] at h'
  exact h'

end ClassicalFPP.SectionEight.DiagonalChamber
