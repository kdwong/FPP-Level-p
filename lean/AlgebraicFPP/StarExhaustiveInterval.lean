import AlgebraicFPP.StarRealAxes
import ClassicalFPP.SectionEightRealAxes

/-! The complete retained interval for the orthogonal quaternionic pair
and its connected spin cover. -/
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

/-- The full interval of a lowest type admits the ordinary series and
the comparisons at all the permitted neighboring exterior-square types.
The original compact coordinates need no normalization on the split part. -/
theorem starWholeSeries (K : CompactRealization A)
    (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
    (hP : P.AdjointDefinedOverReal) (hD : D.HasKillingNorm)
    (hX : Simple X) (Λ : J.DominantRealParameter)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (hH : ∃ H, HermitianOn (E) X H)
    (hl : D.IsLowestJoint (E) X.obj.toJointRepresentation μ)
    (hw : D.IsHighestWeight μ (C.weight m)) (W : Longest (S) n t) :
    StarWholeSeries ha X C μ W := by
  have hn : 1 < n := by
    simpa only [Fintype.card_fin] using Fintype.one_lt_card_iff_nontrivial.mpr
      (inferInstance : Nontrivial (Fin n))
  let r := n / 2 - 1
  let δ := n % 2
  have hd : n = 2 * (r + 1) + δ := by unfold r δ; omega
  have hδ : δ ≤ 1 := by unfold δ; omega
  obtain ⟨s,hs⟩ := C.exists_real_axes hd (U) hD
  let C' := C.rescaled s
  have hw' : D.IsHighestWeight μ (C'.weight m) := hw
  exact starWholeSeries_of_real_axes ha C' K hK hP hD hX Λ hχ hH hl hw' W
    (C'.chamber (Sites.shifted_strict hm hp)) hd hδ hs

end ClassicalFPP.ABPTV
