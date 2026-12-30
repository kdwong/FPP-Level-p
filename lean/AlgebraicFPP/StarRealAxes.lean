import AlgebraicFPP.StarInducedRow
import AlgebraicFPP.StarOrderedCharacter

/-! The full retained interval for a real system of split axes. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 3900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
open RationalComodule SectionEight OrdinaryGrading SectionNine

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P}
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] {n : ℕ} [Nontrivial (Fin n)] {t : ℤ}
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A)) {X : HC.{0} (ambient P ha)}
  (C : StarCoordinates D n) {μ : CompactType A}
  {m : Fin n → ℤ} {hm : Antitone m} {hp : ∀ i j, m i % 2 = m j % 2}
  {J : PositiveCartan (ℂ ⊗[ℝ] g)}

local notation "E" => ambientPresentation P ha
local notation "S" => Sites.ofWeight m hm hp
local notation "U" => C.chamber (Sites.shifted_strict hm hp)
local notation "twist₀" => (t : ℝ) / 2

/-- The lowest compact character determines a split inducing series
with an ordered real parameter and the required signature comparisons. -/
theorem starWholeSeries_of_real_axes (K : CompactRealization A)
    (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
    (hP : P.AdjointDefinedOverReal) (hD : D.HasKillingNorm)
    (hX : Simple X) (Λ : J.DominantRealParameter)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (hH : ∃ H, HermitianOn (E) X H)
    (hl : D.IsLowestJoint (E) X.obj.toJointRepresentation μ)
    (hw : D.IsHighestWeight μ (C.weight m)) (W : Longest (S) n t)
    {z : Fin n → ℝ} (T : DiagonalChamber C z)
    {r δ : ℕ} (hd : n = 2*(r+1) + δ) (hδ : δ ≤ 1)
    (hr : ∀ i, complexificationConjugation g (C.splitAxis hd i) = C.splitAxis hd i) :
    StarWholeSeries ha X C μ W := by
  letI := (E)
  obtain ⟨y,hy,hy',hc⟩ := star_ordered_character C K hK hP Λ hχ hl.1 hw W T hd hδ hr
  exact starWholeSeries_of_inducing_character ha C K hK hP hD hX hH hl hw W T hd hδ hr y hy hy' hc

end ClassicalFPP.ABPTV
