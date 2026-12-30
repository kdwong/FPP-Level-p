import AlgebraicFPP.StarInterval
import ClassicalFPP.SectionEightUnitaryParabolic
import ClassicalFPP.SectionEightFoldedParameter

/-! The selected unitary chains and the interval series have the same
parameter on the fine Cartan. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.DiagonalChamber
open SectionSix ABPTV RationalComodule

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

/-- Comparison on the common fine Cartan is valid even when some
positive contents were contracted to zero on the interval side. -/
theorem unitary_selection :
    let ψ := (Zᵢ).parameter + (Qᵢ).rhoU
    ∃ (B : Type) (_ : CommRing B) (_ : HopfAlgebra ℂ B)
      (Q : ProperThetaStableParabolic P B) (V₀ : Q.ambientPair.Presentation),
      letI := V₀
      ∃ (V : BottomLayerCartan D Q) (J : ABPTV.BottomLayerInput V X),
        J.lowestType = μ ∧ J.weight = C.weight m ∧
        J.lambdaA = realCoordinateWeightMap C.basis (S).signedContent ∧
        V.compactGrading = C.diagonalElement (S).unitaryGrade ∧
        ∀ i, let y := ((C.foldedBasis (Uᵢ)).repr ψ i).re
             let x := (C.basis.repr ((V.fineParameter J (ABPTV.theorem23 P)).comp
               V.includeCompact) i).re
             |y| = |(S).orientation i * x| ∧
               (0 < Longest.height (S) d i → y = (S).orientation i * x) := by
  obtain ⟨b,hb,hn,hc,hg⟩ := T.unitary_weight hD L hd hK hP
  let Q := (Uᵢ).projectedParameterParabolic b hb hn
  let V := (Uᵢ).atWeight b hb hn
  let J := (Uᵢ).onGrading b hb hn (Iᵢ) hc
  refine ⟨_,inferInstance,inferInstance,Q,inferInstance,V,J,rfl,rfl,rfl,hg,?_⟩
  have he : V.fineParameter J (ABPTV.theorem23 P) = (Zᵢ).parameter + (Qᵢ).rhoU :=
    ((Uᵢ).fineParameter_onGrading (Iᵢ) (ABPTV.theorem23 P) b hb hn hc).trans
      ((Uᵢ).selected_parameter_shift (Iᵢ) (ABPTV.theorem23 P)).symm
  intro i
  dsimp only
  rw [he]
  exact C.folded_parameter (Uᵢ) _ (T.compact_grading hD L hd hK hP) i

end ClassicalFPP.SectionEight.DiagonalChamber
