import ClassicalFPP.SectionSixVectorRule
import ClassicalFPP.SectionFiveResidualTransfer

/-! Orthogonal vector neighbours in the whole module and in a selected Levi product. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFive
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2048
namespace ClassicalFPP.SectionSix
variable {a b ε δ : ℕ}

section Pair

variable {A g V : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A g} {D : CompactWeightData P} {X : HarishChandraAction P V}
  (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h))

/-- Reality of the two compact rows on the imaginary compact Cartan. -/
def RealRows : Prop :=
  ∀ {B : Type} [CommRing B] [HopfAlgebra ℂ B] {Q : ProperThetaStableParabolic P B}
    (C : BottomLayerCartan D Q) (w : Fin a → ℤ) (w' : Fin b → ℤ),
    C.IsRealWeight (signedRows e w w')

/-- Passage from a single retained factor to the full first noncompact
level. The sign of the common nonzero multiplier is immaterial. -/
theorem vector_factor_indefinite {A' l : Type} [CommRing A'] [HopfAlgebra ℝ A']
    [LieRing l] [LieAlgebra ℂ l] {R : PairCoordinates (ℂ ⊗[ℝ] A') l}
    {γ : PairConjugation R} {J : GKModule.{0} R} {U T : CompactType A'}
    {μ : CompactType A} {α : Weight a} {β : Weight b}
    {w : Fin a → ℤ} {w' : Fin b → ℤ} {h23 : Theorem23Statement P}
    (hr : RealRows e) (rule : OrthogonalVectorRule e ε δ)
    (hα : Antitone α) (hβ : Antitone β)
    (hμ : D.IsHighestWeight μ (integralRows e α β))
    (hlow : D.IsLowest X.compactAction μ)
    (H : X.InvariantHermitianForm) (hH : H.Nondegenerate)
    (hw : VectorNeighbor ε α w) (hw' : VectorNeighbor δ β w')
    (hJ : J.IsIrreducible) (hadm : J.IsHarishChandra) (pts : CompactRealization γ)
    (hpos : ResidualPosition D X μ (integralRows e α β)
      (signedRows e w w' - integralRows e α β) h23 γ J U T)
    (hs : ResidualSigns γ J U T) :
    IndefiniteOn H.toForm (X.firstNoncompactLevel D) := by
  obtain ⟨τ, hτ, hn⟩ := rule α β μ hα hβ hμ w w' hw hw'
  have eq : integralRows e α β + (signedRows e w w' - integralRows e α β) =
      signedRows e w w' := by abel
  apply hpos.indefinite H hH hlow hJ (J.admissible hadm) pts hs
  · intro B _ _ Q C
    rw [eq]
    exact compactDominant_of_real_highest C (hr C _ _) hτ
  rw [eq]
  exact ⟨τ, hτ, hn⟩

end Pair

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

theorem signature_real_rows :
    RealRows (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD) := by
  intro B _ _ Q C w w'
  exact signature_isRealWeight_realCoordinateWeightMap
    (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD _

end ClassicalFPP.SectionSix
