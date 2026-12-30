import AlgebraicFPP.StarRefinedConstituent
import AlgebraicFPP.StarUnitarySelection
import ClassicalFPP.SectionEightSubquotientSelection
import ClassicalFPP.SectionEightUnitaryPacketChains

/-! The ordinary unitary chains at each selected level of the interval. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 2050000
set_option maxRecDepth 4400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace SectionEight.DiagonalChamber
open SectionSix SectionFour ABPTV RationalComodule

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P}
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [R : P.pairCoordinates.Presentation]
  {n d : ℕ} {t : ℤ} [Nontrivial (Fin n)] {C : StarCoordinates D n}
  {m : Fin n → ℤ} {hm : Antitone m} {hp : ∀ i j, m i % 2 = m j % 2}

local notation "S" => Sites.ofWeight m hm hp
variable (T : DiagonalChamber C (Sites.ofWeight m hm hp).shifted) (hD : D.HasKillingNorm)
  (L : Longest (Sites.ofWeight m hm hp) d t) (hd : d < n)
  (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
  (hP : P.AdjointDefinedOverReal)
local notation "Qᵢ" => T.parabolic hD L hd
local notation "Uᵢ" => T.bottom hD L hd hK hP
variable [(T.parabolic hD L hd).ambientPair.Presentation]
  {X : HC.{0} R.pair} {μ : CompactType A} (hX : Simple X)
  (hl : D.IsLowestJoint R X.obj.toJointRepresentation μ)
  (hw : D.IsHighestWeight μ (C.weight m))

local notation "Iᵢ" => T.input hD L hd hK hP hX hl hw
local notation "Zᵢ" => T.selected hD L hd hK hP hX hl hw

/-- At every strict positive level the refined constituent determines
the unitary chain, including its embedding and its lowest compact type. -/
theorem classified_unit_chains (K : CompactRealization A)
    (p : DefiningProjection P C.phi) (hr : C.IsRealMatrix) (hu : UnitarySummandInputs)
    {G : PositiveCartan (ℂ ⊗[ℝ] g)} (Λ : G.DominantRealParameter)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (hH : ∃ H, HermitianOn R X H) :
    C.UnitChains X μ L (fun i ↦
      ((C.foldedBasis (Uᵢ)).repr ((Zᵢ).parameter + (Qᵢ).rhoU) i).re) := by
  obtain ⟨c,hc,hn,hV,hg⟩ := T.unitary_weight hD L hd hK hP
  let Q := (Uᵢ).projectedParameterParabolic c hc hn
  let V := (Uᵢ).atWeight c hc hn
  let J := (Uᵢ).onGrading c hc hn (Iᵢ) hV
  let Z := V.selectedAtFineParameter J (ABPTV.theorem23 P)
  let ψ := (Uᵢ).fineParameter (Iᵢ) (ABPTV.theorem23 P)
  let ν := Z.parameter.comp V.includeCompact
  have hZ : Z.parameter + Q.rhoU = ψ :=
    (V.selected_parameter_shift J (ABPTV.theorem23 P)).trans
      ((Uᵢ).fineParameter_onGrading (Iᵢ) (ABPTV.theorem23 P) c hc hn hV)
  have eq : ν + Q.rhoU.comp V.includeCompact = ψ.comp (Uᵢ).includeCompact :=
    congrArg (fun f ↦ f.comp V.includeCompact) hZ
  have he := C.shifted_lowest_at_component V Z.lowestWeight hm hp Z.weight_shift
  have hs : SymmetricDifferences (S).content (fun i ↦
      C.oriented (S) (ν + Q.rhoU.comp V.includeCompact) i - (S).content i) := by
    rw [eq]
    exact T.content_symmetry hD L hd hK hP hX hl hw
  have ho := sites_order (hm := hm) (hp := hp)
  intro i hi
  let a := |(S).unitaryGrade i|
  have ha : 0 < a := (S).positive_grade hi
  let u := (S).rowTwist a ha i
  obtain ⟨B,hB,hwt,hc'⟩ := C.component_datum V (S) hg a ha Z.lowestWeight ν he ho i hs
  have hW := T.refined_constituent hD L hd hK hP hX hl hw c hc hn hV hg
    Λ hχ a ha u B hB hwt hc'
  have hsel := C.selects_of_refined_subquotient V (S) hg a ha hD K hK p hr hu ho i rfl
    Z.inducing Z.irreducible Z.harishChandra Z.lowestType Z.lowestWeight Z.lowest he
    u B hB hwt hW
  refine C.placement_of_constituent hD V hg a ha J K hK rfl rfl hH
    ν u B hB hwt hc' hsel ?_ i rfl hi
  intro j
  dsimp only
  rw [eq,show (Zᵢ).parameter + (Qᵢ).rhoU = ψ from
    (Uᵢ).selected_parameter_shift (Iᵢ) (ABPTV.theorem23 P)]
  exact C.folded_parameter (Uᵢ) ψ (T.compact_grading hD L hd hK hP) j

end SectionEight.DiagonalChamber

end ClassicalFPP
