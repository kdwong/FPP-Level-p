import SharedGK.Modules.Basic
import AlgebraicFPP.RefinedConstituentTransport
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
set_option maxHeartbeats 300000
set_option Elab.async false
set_option maxRecDepth 4400
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
namespace ClassicalFPP
namespace SectionEight.DiagonalChamber
open SectionSix SectionFour ABPTV RationalComodule

private theorem shifted_restrictions {E H : Type} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup H] [Module ℂ H] (j : E →ₗ[ℂ] H)
    (U : Submodule ℝ (Module.Dual ℂ H)) (w r r' z r₀ : Module.Dual ℂ H)
    (hw : w ∈ U) (hr : r ∈ U) (hr' : r' ∈ U) (h : w + r = z + r₀) :
    let φ := w + r - r'
    φ ∈ U ∧ (φ + r').comp j = z.comp j + r₀.comp j ∧
      (φ + r').comp j = (w + r).comp j := by
  dsimp only
  refine ⟨U.sub_mem (U.add_mem hw hr) hr', ?_, ?_⟩
  · rw [sub_add_cancel, h]
    ext x
    rfl
  · rw [sub_add_cancel]

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P}
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [R : P.pairCoordinates.Presentation]
  {n d : ℕ} {t : ℤ} [Nontrivial (Fin n)] {C : StarCoordinates D n}
  {m : Fin n → ℤ} {hm : Antitone m} {hp : ∀ i j, m i % 2 = m j % 2}

local notation "S" => Sites.ofWeight m hm hp
section
variable {F : Type} [CommRing F] [HopfAlgebra ℂ F]
  {Q : ProperThetaStableParabolic P F} [Q.ambientPair.Presentation]
  (Y : BottomLayerCartan D Q) {X : HC.{0} R.pair}
  (c : Y.Weight) (hc : Y.Dominant (fun _ ↦ True) c) (hnc : c ≠ 0)
local notation "Q₀" => Y.projectedParameterParabolic c hc hnc
local notation "V₀" => Y.atWeight c hc hnc

/-- Only the two shifts of lowest weights and the projected parameter
of the finer grading enter the restriction to a component. -/
private theorem refined_at_weights
    (μz lz μw lw : Module.Dual ℂ D.h)
    (hz : C.weight m = μz) (hw : C.weight m = μw)
    (hlw : lw = realCoordinateWeightMap C.basis (S).signedContent)
    (Z : CorrespondingLeviDatum (V₀) X μz lz)
    (hg : (V₀).compactGrading = C.diagonalElement (S).unitaryGrade)
    (a : ℝ) (ha : 0 < a) (u : ℝ)
    (B : UnitaryBlockDatum (contentLevelIndexSet (S).unitaryGrade a).card
      (contentLevelIndexSet (S).unitaryGrade (-a)).card)
    (hB : B.IsValid) (hw' : B.lowestWeight = C.componentWeight (S) a Z.lowestWeight u)
    (hB' : B.LabelledCharacter (C.componentParameter (S) a (Z.parameter.comp (V₀).includeCompact) u))
    (b : Y.Weight) (hb : Y.Dominant (fun _ ↦ True) b) (hn : b ≠ 0)
    (hg' : (Y.atWeight b hb hn).compactGrading = C.diagonalElement (S).signedContent)
    (e : Y.Weight) (he : Y.Dominant (fun _ ↦ True) e) (he₀ : e ≠ 0)
    (W : CorrespondingLeviDatum (Y.atWeight e he he₀) X μw lw)
    (M : NestedNormalizedParabolicData (Y.projectedParameterParabolic e he he₀) (Q₀))
    (hf : (Y.atWeight e he he₀).compactGrading = C.diagonalElement ((S).componentGrade a))
    (hW : W.parameter + (Y.projectedParameterParabolic e he he₀).rhoU =
      Z.parameter + (Q₀).rhoU)
    (hWreal : W.parameter ∈ (Y.projectedParameterParabolic e he he₀).C.rootSystem.rootSpan ℝ)
    (hs : Representations.IsSubquotient Z.inducing
      ((M.relative.rightInductionFunctor (Q₀).levi_preservesBracket M.relative.degree).obj W.inducing)) :
    C.RefinedConstituent (Q := Q₀) (S) a Z.inducing u B := by
  let w : Module.Dual ℂ Q.C.h := W.parameter
  let r : Module.Dual ℂ Q.C.h := (Y.projectedParameterParabolic e he he₀).rhoU
  let r' : Module.Dual ℂ Q.C.h := (Y.projectedParameterParabolic b hb hn).rhoU
  let z : Module.Dual ℂ Q.C.h := Z.parameter
  let r₀ : Module.Dual ℂ Q.C.h := (Q₀).rhoU
  let φ := w + r - r'
  have H : φ ∈ Q.C.rootSystem.rootSpan ℝ ∧
      (φ + r').comp Y.includeCompact = z.comp Y.includeCompact + r₀.comp Y.includeCompact ∧
      (φ + r').comp Y.includeCompact = (w + r).comp Y.includeCompact :=
    shifted_restrictions (E := D.h) (H := Q.C.h) Y.includeCompact (Q.C.rootSystem.rootSpan ℝ)
      w r r' z r₀ hWreal (Y.projectedParameterParabolic e he he₀).rhoU_mem_real
      (Y.projectedParameterParabolic b hb hn).rhoU_mem_real hW
  exact C.refined_constituent_of_normalized_restrictions (S)
    (V₀) (Y.atWeight e he he₀) (Y.atWeight b hb hn) Z.inducing M
    (X := X) (μ := μw) (lambda := lw) W a ha u B hB
    Z.lowestWeight (Z.parameter.comp (V₀).includeCompact)
    (C.shifted_lowest_at_component (V₀) Z.lowestWeight hm hp (hz.trans Z.weight_shift))
    hw' hB' hg hf hg' φ H.1 hWreal H.2.1 H.2.2 hlw
    (C.shifted_lowest_at_component (Y.atWeight e he he₀) W.lowestWeight hm hp
      (hw.trans W.weight_shift)) hs

end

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
set_option maxHeartbeats 560000 in
include hg in
theorem refined_constituent_of_stage
    (Z : CorrespondingLeviDatum (V₀) X (J₀).weight (J₀).lambdaA)
    {G : PositiveCartan (ℂ ⊗[ℝ] g)} (Λ : G.DominantRealParameter)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (hZ : Z.parameter + (Q₀).rhoU = (Uᵢ).fineParameter (Iᵢ) (ABPTV.theorem23 P))
    (a : ℝ) (ha : 0 < a) (u : ℝ)
    (B : UnitaryBlockDatum (contentLevelIndexSet (S).unitaryGrade a).card
      (contentLevelIndexSet (S).unitaryGrade (-a)).card)
    (hB : B.IsValid) (hw' : B.lowestWeight = C.componentWeight (S) a Z.lowestWeight u)
    (hB' : B.LabelledCharacter (C.componentParameter (S) a (Z.parameter.comp (V₀).includeCompact) u))
    (b : (Uᵢ).Weight) (hb : (Uᵢ).Dominant (fun _ ↦ True) b) (hn : b ≠ 0)
    (ht : ((Uᵢ).atWeight b hb hn).ContainsLambdaAParabolic (Iᵢ).lambdaA)
    (hg' : ((Uᵢ).atWeight b hb hn).compactGrading = C.diagonalElement (S).signedContent)
    (e : (Uᵢ).Weight) (he : (Uᵢ).Dominant (fun _ ↦ True) e) (he₀ : e ≠ 0)
    (W : CorrespondingLeviDatum ((Uᵢ).atWeight e he he₀) X (Iᵢ).weight (Iᵢ).lambdaA)
    (M : NestedNormalizedParabolicData ((Uᵢ).projectedParameterParabolic e he he₀) (Q₀))
    (hf : ((Uᵢ).atWeight e he he₀).compactGrading = C.diagonalElement ((S).componentGrade a))
    (hW : W.parameter + ((Uᵢ).projectedParameterParabolic e he he₀).rhoU =
      (Uᵢ).fineParameter (Iᵢ) (ABPTV.theorem23 P))
    (hs : Representations.IsSubquotient Z.inducing
      ((M.relative.rightInductionFunctor (Q₀).levi_preservesBracket M.relative.degree).obj W.inducing)) :
    C.RefinedConstituent (Q := Q₀) (S) a Z.inducing u B := by
  exact refined_at_weights (C := C) (m := m) (hm := hm) (hp := hp)
    (Uᵢ) c hc hnc (J₀).weight (J₀).lambdaA (Iᵢ).weight (Iᵢ).lambdaA rfl rfl rfl
    Z hg a ha u B hB hw' hB' b hb hn hg' e he he₀ W M hf
    (hW.trans hZ.symm) (W.parameter_real hX Λ hχ) hs

end SectionEight.DiagonalChamber

end ClassicalFPP
