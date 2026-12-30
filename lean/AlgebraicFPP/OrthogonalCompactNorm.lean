import SharedGK.Modules.Basic
import AlgebraicFPP.OrthogonalCompactReality
import ClassicalFPP.SectionSixStandardCompactPositive
import AlgebraicFPP.CompactRootTriples

noncomputable section
open Matrix Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2200
set_option maxHeartbeats 440000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

variable {a b : ℕ} (E F : Type) [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E (Fin a) F (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra E (Fin a) F (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra E (Fin a) F (Fin b)))
  (hθ : P.theta = signatureRealCartan E (Fin a) F (Fin b))
  [Subsingleton E] [Subsingleton F]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra E (Fin a) F (Fin b))]
  [P.pairCoordinates.Presentation]

local notation "𝔱" => signatureStandardCompactCartan E (Fin a) F (Fin b) P
local notation "q₀" => signatureStandardCompactCartanEquiv E (Fin a) F (Fin b) P hθ

/-- The two rows of positive plane coordinates give a regular element
of the compact Cartan, including the cases in which a row is empty. -/
private theorem regular_for_signature :
    letI := isCartanSubalgebra_signatureStandardCompactCartan E (Fin a) F (Fin b) P hθ
    ∀ α : (𝔱).root, (α.val ((q₀).symm (signaturePositivePlaneCoordinate a b))).re ≠ 0 := by
  letI := isCartanSubalgebra_signatureStandardCompactCartan E (Fin a) F (Fin b) P hθ
  let T := (q₀).symm (signaturePositivePlaneCoordinate a b)
  let η := cartanWeightRealEvaluation (𝔱) T
  let e := signatureStandardCompactWeight E (Fin a) F (Fin b) P
  have h (i : Fin a ⊕ Fin b) : η (e i) = (signaturePositivePlaneCoordinate a b i).re := by
    change ((q₀) ((q₀).symm (signaturePositivePlaneCoordinate a b)) i).re = _
    rw [LinearEquiv.apply_symm_apply]
  intro α
  have hv : α.val.toLinear ∈ compactRowCoordinateRoots E (fun i ↦ e (.inl i)) ∪
      compactRowCoordinateRoots F (fun i ↦ e (.inr i)) := by
    rw [← signature_standard_compact_roots E (Fin a) F (Fin b) P hθ]
    exact ⟨α,rfl⟩
  rcases hv with hv | hv
  · refine compactRowCoordinateRoots_regular E η _ ?_ ?_ hv
    · intro i
      rw [h]
      exact descendingNatCoordinate_pos i
    · simpa only [h,signaturePositivePlaneCoordinate] using descendingNatCoordinate_strictAnti a
  · refine compactRowCoordinateRoots_regular F η _ ?_ ?_ hv
    · intro i
      rw [h]
      exact descendingNatCoordinate_pos i
    · simpa only [h,signaturePositivePlaneCoordinate] using descendingNatCoordinate_strictAnti b

/-- The compact weight data and its Killing norm are determined by
the real rotation coordinates and the choice of positive rows. -/
theorem signature_compact_weights
    (hp : RationalComodule.AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hk : ∀ x : ℂ ⊗[ℝ] A₀, x*x = x → x = 0 ∨ x = 1) :
    ∃ D : CompactWeightData P, ∃ hD : D.h = (𝔱),
      D.positiveElement = signatureChosenPositiveElement E F P D hθ hD ∧ D.HasKillingNorm := by
  letI := isCartanSubalgebra_signatureStandardCompactCartan E (Fin a) F (Fin b) P hθ
  have hs := signature_standard_stable E (Fin a) F (Fin b) P hθ
  obtain ⟨D,hD,_,hn⟩ := CompactFactor.compact_data (𝔱) hs hp hk
    ((q₀).symm (signaturePositivePlaneCoordinate a b)) (regular_for_signature E F P hθ)
    (CompactFactor.imaginary_triples (𝔱) hs)
  exact ⟨signatureStandardPositiveWeightData E F P D hθ hD,hD,rfl,hn⟩

end ClassicalFPP.SectionSix
