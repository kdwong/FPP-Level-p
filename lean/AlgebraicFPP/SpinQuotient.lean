import AlgebraicFPP.OrthogonalAction
import AlgebraicFPP.HCForms
import AlgebraicFPP.SpinSignature

/-! The orthogonal double cover. The proof separates the two
central characters and uses the same Cartan parameter for both. -/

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

variable (hθ : (p.upstairs P).theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  (hD : (p.weights D).h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) (p.upstairs P))
  (order : ε ≤ δ) (hδ : δ ≤ 1)
  (hpos : (p.weights D).positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) (p.upstairs P) (p.weights D) hθ hD)
  (R : SpinTorus (p.weights D) (Basis.ofEquivFun
    (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) (p.upstairs P) (p.weights D) hθ hD)))
  (J : PositiveCartan (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))

include q in
/-- Under the family identifications for genuine representations,
the first-level assertion for the double cover is equivalent to
the assertion for its orthogonal quotient. -/
theorem firstLevel_spin_iff
    (K : ABPTV.CompactRealization B₀)
    (hz : toConv (R.z.comp p.pullℂ.toAlgHom) = 1)
    (hk : ∀ k : WithConv ((ℂ ⊗[ℝ] B₀) →ₐ[ℂ] ℂ),
      toConv (k.ofConv.comp p.pullℂ.toAlgHom) = 1 → k = 1 ∨ k = toConv R.z)
    (hgood : GoodRangeIrreducibility (R := ambientPresentation (p.upstairs P) hb) (p.upstairs P))
    (hs : HasSpinFamilies (ρP := ambientPresentation (p.upstairs P) hb) (p.upstairs P) hθ (p.weights D) hD order hδ hpos R J) :
    FirstLevelAssertion hb (p.weights D) J ↔ FirstLevelAssertion ha D J := by
  have h := genuineAssertion (ρP := ambientPresentation (p.upstairs P) hb) (p.upstairs P) hθ (p.weights D) hD order hδ hpos R J hgood hs
  exact (p.firstLevel_double_cover (P := P) (ρP := ambientPresentation P ha) ha hb q K R.z hz hk D J).trans
    (and_iff_left h)

end ClassicalFPP.ABPTV.Inflation
