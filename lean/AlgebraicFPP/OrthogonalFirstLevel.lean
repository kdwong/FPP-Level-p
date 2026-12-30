import SharedGK.Modules.Basic
import AlgebraicFPP.OrthogonalTypeDichotomy
import AlgebraicFPP.IntegralSignature
import AlgebraicFPP.SpinSignature

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 990000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionSix
open SectionSeven

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "B₀" => Basis.ofEquivFun
  (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)] (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))

variable (order : ε ≤ δ) (hδ : δ ≤ 1)
  (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
local notation "r" => ABPTV.ambientPresentation P ha

/-- The two families suffice on the same linear group. A half-integral
coordinate gives the genuine central sign on the whole module. Otherwise
the ordinary argument applies directly to the integral lowest type. -/
theorem firstLevel_orthogonal_linear
    (R : SpinTorus D (B₀))
    (J : PositiveCartan (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
    (hgood : ABPTV.GoodRangeIrreducibility (R := r) P)
    (hi : HasIntegralFamilies (ρP := r) P hθ D hD (order.trans hδ) hδ hpos J)
    (hs : HasSpinFamilies (ρP := r) P hθ D hD order hδ hpos R J) :
    ABPTV.FirstLevelAssertion ha D J := by
  letI ρP := ABPTV.ambientPresentation P ha
  apply ABPTV.firstLevelAssertion_of_presented ha D J
  intro X H Λ hX hH hχ hno hout
  letI : Nontrivial X.obj.V := hX.1
  obtain ⟨μ,hlow⟩ := D.exists_lowest (ABPTV.inCoordinates (r) X).coaction
  obtain ⟨B,hB,hHopf,Q,T,C,series⟩ := hi X hX ⟨H,hH⟩ Λ hχ hno μ hlow
  letI ρQ := T
  rcases integral_rows_or_genuine P hθ D Q C hD (order.trans hδ) hδ hpos R hX hlow.1
      with hrow | hg
  · obtain ⟨ν,hν,_⟩ := PositiveCartan.existsUnique_dominantParameter Q.C Λ
    exact indefinite_of_integralRows P hθ D Q C hD (order.trans hδ) hδ hpos hX hlow
      hrow H hH ν (by rw [hν]; exact hχ) hgood (series ν hν) hno
      ((PositiveCartan.outside_iff_of_same_character hν).mpr hout)
  · exact genuineAssertion P hθ D hD order hδ hpos R J hgood hs X H Λ hX hg hH hχ hno hout

end ClassicalFPP.SectionSix
