import AlgebraicFPP.OrthogonalAction
import AlgebraicFPP.HCForms
import AlgebraicFPP.IntegralSignature
import AlgebraicFPP.SpinQuotient

/-! The orthogonal pair and its spin double cover. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 760000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.ABPTV.Inflation
open SectionTen SectionSeven WithConv

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  {B₀ : Type} [CommRing B₀] [HopfAlgebra ℝ B₀]
  (p : Inflation A₀ B₀) (D : CompactWeightData P)
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] B₀)]
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀)) (hb : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] B₀))
  (q : CentralQuotient (p.compact ha hb P))

variable (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)
  (order : ε ≤ δ) (hδ : δ ≤ 1)
  (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
  (R₀ : CompactTorusMap D (Basis.ofEquivFun
    (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)) 1)
  (R : SpinTorus (p.weights D) (Basis.ofEquivFun
    (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
      (p.upstairs P) (p.weights D) hθ hD)))
  (J : PositiveCartan (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))

include q R₀ in
/-- The first-level assertions for the orthogonal pair and its spin double cover
under the hypotheses on the inducing families of Sections 6 and 7. -/
theorem firstLevel_orthogonal_pair
    (K : ABPTV.CompactRealization B₀)
    (hz : toConv (R.z.comp p.pullℂ.toAlgHom) = 1)
    (hk : ∀ k : WithConv ((ℂ ⊗[ℝ] B₀) →ₐ[ℂ] ℂ),
      toConv (k.ofConv.comp p.pullℂ.toAlgHom) = 1 → k = 1 ∨ k = toConv R.z)
    (hgood₀ : GoodRangeIrreducibility (R := ambientPresentation P ha) P)
    (hgood : GoodRangeIrreducibility (R := ambientPresentation (p.upstairs P) hb) (p.upstairs P))
    (hi : HasIntegralFamilies (ρP := ambientPresentation P ha) P hθ D hD (order.trans hδ) hδ hpos J)
    (hs : HasSpinFamilies (ρP := ambientPresentation (p.upstairs P) hb) (p.upstairs P) hθ (p.weights D) hD order hδ hpos R J) :
    FirstLevelAssertion ha D J ∧ FirstLevelAssertion hb (p.weights D) J := by
  letI : P.pairCoordinates.Presentation := ambientPresentation P ha
  have ho := firstLevel_integral P hθ D hD ha (order.trans hδ) hδ hpos R₀ J hgood₀ hi
  have he := firstLevel_spin_iff P p D ha hb q hθ hD order hδ hpos R J K hz hk hgood hs
  exact ⟨ho,he.mpr ho⟩

end ClassicalFPP.ABPTV.Inflation
