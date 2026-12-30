import AlgebraicFPP.StarDeterminantMoving
import ClassicalFPP.SectionEightDeterminantSpectrum

/-! The residual spectrum criterion follows from the dominant central character. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1480000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
open RationalComodule SectionEight SectionThree SectionSix SectionSix.IntegralDatum

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {D : CompactWeightData P} {n : ℕ} [Nontrivial (Fin n)]
  {C : StarCoordinates D n} {z : Fin n → ℝ}
  (T : DiagonalChamber C z) {r δ : ℕ} (hd : n = 2*(r+1)+δ)
  {x : Fin (r+1) → ℝ} {t ε : ℤ}

local notation "twist₀" => (t:ℝ)/2

/-- A violation for the dominant infinitesimal character is already
visible in the absolute coordinates of the inducing row. -/
theorem determinant_spectrum_of_character (hδ : δ ≤ 1)
    (hn : ∀ i, 0 ≤ x i) (Λ : T.ordinaryCartan.DominantRealParameter)
    (hc : T.ordinaryCartan.centralCharacter (T.ordinaryParameter hd ((t:ℂ)/2) x) =
      Λ.centralCharacter) (hout : Λ.OutsideFPP) :
    OutsideDeterminantSpectrum x δ t := by
  let ψ := T.ordinaryParameter hd ((t:ℂ)/2) x
  obtain ⟨α,_,hα⟩ := character_simpleViolation T.ordinaryCartan Λ ψ hc hout
  let v := fun i ↦ (T.basis.repr ψ i).re
  have out : Violation 0 v := hα.orthogonal (d := 0) T.basis T.root_range
  let E := residualOrdering hd
  have he (i) : |v (E i)| = entry x δ (twist₀) i := by
    have he' := T.ordinary_absolute_spectrum hd hδ x (twist₀) hn i
    have hu : ((twist₀ : ℝ) : ℂ) = (t:ℂ)/2 := by push_cast <;> rfl
    rw [hu] at he'
    exact he'
  rcases out with ⟨ℓ,b,h⟩ | ⟨h,_⟩ | ⟨_,_,h⟩
  · have hr : Set.range (entry x δ (twist₀)) = Set.range (fun i ↦ |v i|) := by
      rw [← E.surjective.range_comp (fun i ↦ |v i|)]
      exact congrArg Set.range (funext fun i ↦ (he i).symm)
    exact Or.inl ⟨ℓ,b,hr.symm ▸ h⟩
  · norm_num at h
  right
  intro i j hij
  rw [← he,← he]
  exact h _ _ (E.injective.ne hij)

end ClassicalFPP.ABPTV
