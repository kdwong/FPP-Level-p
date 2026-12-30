import AlgebraicFPP.OrthogonalCombined
import AlgebraicFPP.IntegralBlockSignature
import AlgebraicFPP.SpinBlockSignature

/-! The two orthogonal first-level conclusions from complete unitary
blocks, the signed ordinary series, and the given spin inductions. -/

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
  (R : SpinTorus (p.weights D) (Basis.ofEquivFun
    (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
      (p.upstairs P) (p.weights D) hθ hD)))
  (J : PositiveCartan (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))

include q in
/-- The equality of block multiplicities determines the plane exponents
and their ambiguity under permutations. The choice of sign on a real
line is part of the ordinary inducing character. -/
theorem firstLevel_orthogonal_spin_of_blocks
    (K : ABPTV.CompactRealization B₀)
    (hz : toConv (R.z.comp p.pullℂ.toAlgHom) = 1)
    (hk : ∀ k : WithConv ((ℂ ⊗[ℝ] B₀) →ₐ[ℂ] ℂ),
      toConv (k.ofConv.comp p.pullℂ.toAlgHom) = 1 → k = 1 ∨ k = toConv R.z)
    (hgood₀ : GoodRangeIrreducibility (R := ambientPresentation P ha) P)
    (hgood : GoodRangeIrreducibility (R := ambientPresentation (p.upstairs P) hb) (p.upstairs P))
    (hi : HasIntegralBlockFamilies (ρP := ambientPresentation P ha) P hθ D hD (order.trans hδ) hδ hpos J)
    (hs : HasSpinBlockFamilies (ρP := ambientPresentation (p.upstairs P) hb) (p.upstairs P) hθ (p.weights D) hD order hδ hpos R J) :
    FirstLevelAssertion ha D J ∧ FirstLevelAssertion hb (p.weights D) J := by
  refine firstLevel_orthogonal_spin P p D ha hb q hθ hD order hδ hpos R J
    K hz hk hgood₀ hgood ?_ ?_
  · exact HasIntegralBlockFamilies.families (ρP := ambientPresentation P ha)
      P hθ D hD (order.trans hδ) hδ hpos J hi
  exact HasSpinBlockFamilies.families (ρP := ambientPresentation (p.upstairs P) hb)
    (p.upstairs P) hθ (p.weights D) hD order hδ hpos R J hs

end ClassicalFPP.ABPTV.Inflation
