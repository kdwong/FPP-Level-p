import SharedGK.Modules.Basic
import AlgebraicFPP.StarRefinedConstituentStage
import AlgebraicFPP.StarSelectedComponent
import AlgebraicFPP.SelectedRealParameter
import ClassicalFPP.SectionEightRefinedConstituent
import ClassicalFPP.SectionEightComponentInducing

/-! The inducing characters at the intermediate grading of each unitary component. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 160000
set_option diagnostics true
set_option diagnostics true
set_option Elab.async false
set_option maxRecDepth 4400
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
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
variable (c : ((T.bottom hD L hd hK hP)).Weight) (hc : ((T.bottom hD L hd hK hP)).Dominant (fun _ ↦ True) c) (hnc : c ≠ 0)
  (hV : (((T.bottom hD L hd hK hP)).atWeight c hc hnc).ContainsLambdaAParabolic ((T.input hD L hd hK hP hX hl hw)).lambdaA)
  (hg : (((T.bottom hD L hd hK hP)).atWeight c hc hnc).compactGrading = C.diagonalElement ((Sites.ofWeight m hm hp)).unitaryGrade)

local notation "Q₀" => (Uᵢ).projectedParameterParabolic c hc hnc
local notation "V₀" => (Uᵢ).atWeight c hc hnc
local notation "J₀" => (Uᵢ).onGrading c hc hnc (Iᵢ) hV
local notation "Z₀" => (V₀).selectedAtFineParameter (J₀) (ABPTV.theorem23 P)
local notation "ν₀" => (Z₀).parameter.comp (V₀).includeCompact

include hg in
/-- At each nonzero level the intermediate selection has precisely
the character of the labelled fine blocks, and it induces to the same
outer constituent. -/
theorem refined_constituent {G : PositiveCartan (ℂ ⊗[ℝ] g)} (Λ : G.DominantRealParameter)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (a : ℝ) (ha : 0 < a) (u : ℝ)
    (B : UnitaryBlockDatum (contentLevelIndexSet (S).unitaryGrade a).card
      (contentLevelIndexSet (S).unitaryGrade (-a)).card)
    (hB : B.IsValid) (hw' : B.lowestWeight = C.componentWeight (S) a (Z₀).lowestWeight u)
    (hB' : B.LabelledCharacter (C.componentParameter (S) a (ν₀) u)) :
    C.RefinedConstituent (Q := Q₀) (S) a (Z₀).inducing u B := by
  obtain ⟨b,hb,hn,ht,hg'⟩ := T.signed_weight hD L hd hK hP
  let Y := ((Uᵢ).atWeight b hb hn).selectedAtFineParameter
    ((Uᵢ).onGrading b hb hn (Iᵢ) ht) (ABPTV.theorem23 P)
  obtain ⟨e,he,he₀,W,_,M,hf,hW,_,hs⟩ :=
    T.selected_component hD L hd hK hP a b hb hn hg' (Iᵢ) ht Y c hc hnc hg hV (Z₀)
  have hZ : (Z₀).parameter + (Q₀).rhoU = (Uᵢ).fineParameter (Iᵢ) (ABPTV.theorem23 P) :=
    ((V₀).selected_parameter_shift (J₀) (ABPTV.theorem23 P)).trans
      ((Uᵢ).fineParameter_onGrading (Iᵢ) (ABPTV.theorem23 P) c hc hnc hV)
  exact refined_constituent_of_stage T hD L hd hK hP hX hl hw c hc hnc hV hg (Z₀)
    Λ hχ hZ a ha u B hB hw' hB' b hb hn ht hg' e he he₀ W M hf hW hs.1


end SectionEight.DiagonalChamber

end ClassicalFPP
