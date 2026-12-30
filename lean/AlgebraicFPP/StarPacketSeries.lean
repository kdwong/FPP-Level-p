import AlgebraicFPP.StarSelectedChains
import AlgebraicFPP.StarProperUnitaryChains
import AlgebraicFPP.StarExhaustiveInterval

/-! The two inducing series for the even orthogonal real form with compact unitary group. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 4200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
open RationalComodule SectionEight

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P}
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] {n : ℕ} [Nontrivial (Fin n)]
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A)) (C : StarCoordinates D n)
  (J : PositiveCartan (ℂ ⊗[ℝ] g))
local notation "E" => ambientPresentation P ha

/-- Both parts of the inducing series follow from the prescribed
unitary constituent. The full interval uses ordinary induction and
has no unitary classification hypothesis of its own. -/
theorem starSeries_of_unitary_selection
    (K : CompactRealization A)
    (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
    (hP : P.AdjointDefinedOverReal) (hD : D.HasKillingNorm)
    (sel : letI := (E); C.UnitaryPacketSelection) : HasStarSeries ha C J := by
  intro X hX Λ hχ hH μ hl m hm hp hw
  constructor
  · intro t L
    exact starWholeSeries ha C K hK hP hD hX Λ hχ hH hl hw L
  intro d hd t L
  apply starProperSeries_of_unitary_chains K hK hP hD L hd hX Λ hχ hH hl hw
  letI := (E)
  let T := C.chamber (Sites.shifted_strict hm hp)
  let Q := T.parabolic hD L hd
  letI := restrictedPresentation Q (K.reductiveLevis hP Q)
  exact T.selected_unit_chains hD L hd hK hP hX hl hw K sel Λ hχ hH

end ClassicalFPP.ABPTV
