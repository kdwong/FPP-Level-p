import AlgebraicFPP.GeneralLowest
import AlgebraicFPP.UnitarySummandInputs
import AlgebraicFPP.OrthogonalProjectionSeries
import AlgebraicFPP.ShiftedHighestChamber
import AlgebraicFPP.FundamentalBorel
import AlgebraicFPP.Main
import SharedGK.ParabolicPairs.InductionPairs
import SharedGK.RationalRepresentations.SmallPresentation

/-! First-level signatures for the real orthogonal Lie algebras
from the ordinary series of the projected residual constituent. -/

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
open SectionSeven SectionFour CompactFactor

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

local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)] (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))

variable (order : ε ≤ δ) (hδ : δ ≤ 1)
  (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
  (R : SpinTorus D (Basis.ofEquivFun (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)))
  (J : PositiveCartan (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
local notation "r" => ABPTV.ambientPresentation P ha


variable [Nontrivial (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]

include order hδ hpos in
theorem firstLevel_orthogonal_projected
    (K : ABPTV.CompactRealization A₀) (hr : P.AdjointDefinedOverReal)
    (hk : ∀ x : ℂ ⊗[ℝ] A₀, x*x = x → x = 0 ∨ x = 1) (hn : D.HasKillingNorm)
    (hp : HasSignatureAction P) (hu : UnitarySummandInputs)
    (hgood : ABPTV.GoodRangeIrreducibility (R := r) P)
    (hs : HasProjectionSeries (ρP := r) P hθ D hD R) :
    ABPTV.FirstLevelAssertion ha D J := by
  letI := ABPTV.ambientPresentation P ha
  obtain ⟨Z,Q,_,⟨C⟩⟩ := D.fundamental_bottom hn hk hr
  letI : Q.ambientPair.Presentation := ABPTV.leviGroupPresentation Q C.levi_isLinearlyReductive
  apply ABPTV.firstLevelAssertion_of_presented ha D J
  intro X H Λ hX hH hχ hno hout
  letI : Nontrivial X.obj.V := hX.1
  obtain ⟨μ,hlow⟩ := D.exists_lowest (ABPTV.inCoordinates (r) X).coaction
  rcases integral_rows_or_genuine P hθ D Q C hD (order.trans hδ) hδ hpos R hX hlow.1
      with hrow | hg
  · obtain ⟨s,α,β,hα,hβ,hμ⟩ := hrow
    have hrw : RealRows (s.basis (basis₀)) := s.real (signature_real_rows P hθ D hD)
    obtain ⟨B,_,_,Q',T,C',hdom⟩ :=
      C.exists_dominant_shift hμ (hrw C (fun i ↦ α i) (fun j ↦ β j))
    letI := T
    obtain ⟨ν,hν,_⟩ := PositiveCartan.existsUnique_dominantParameter Q'.C Λ
    have hc : HasInfinitesimalCharacter X.obj.lieAction ν.centralCharacter := by
      rw [hν]; exact hχ
    have ho := (PositiveCartan.outside_iff_of_same_character hν).mpr hout
    exact indefinite_of_integral_projection P hθ D Q' C' hD (order.trans hδ) hδ hpos hX hlow s
      K hp hu hα hβ hμ H hH ν hc hgood (fun _ ↦ hdom)
      ((hs Q' C' X μ H ν hX hH hlow hc hno ho s hα hβ).1 hμ hdom) hno ho
  · obtain ⟨s,α,β,hα,hβ,hμ⟩ := genuine_rows P hθ D Q C hD (order.trans hδ) hδ hpos R hg hlow.1
    have hrw : RealRows (s.basis (basis₀)) := s.real (signature_real_rows P hθ D hD)
    obtain ⟨B,_,_,Q',T,C',hdom⟩ :=
      C.exists_dominant_shift hμ (real_shiftedRows (s.basis (basis₀)) hrw C (fun i ↦ α i) (fun j ↦ β j))
    letI := T
    obtain ⟨ν,hν,_⟩ := PositiveCartan.existsUnique_dominantParameter Q'.C Λ
    have hc : HasInfinitesimalCharacter X.obj.lieAction ν.centralCharacter := by
      rw [hν]; exact hχ
    have ho := (PositiveCartan.outside_iff_of_same_character hν).mpr hout
    exact indefinite_of_spin_projection P hθ D Q' C' hD order hδ hpos hX hlow s
      K hp hu hα hβ hμ H hH ν hc hgood (fun _ ↦ hdom)
      ((hs Q' C' X μ H ν hX hH hlow hc hno ho s hα hβ).2 hg hμ hdom) hno ho

end ClassicalFPP.SectionSix
