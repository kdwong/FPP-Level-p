import SharedGK.Modules.Basic
import AlgebraicFPP.SelectedProjectedIntermediate
import AlgebraicFPP.SelectedIntermediate
import AlgebraicFPP.StarContentSymmetry
import ClassicalFPP.SectionEightComponentGrading

/-! An intermediate selection for any one of the unitary components. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option diagnostics true
set_option maxHeartbeats 260000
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
  {X : HC.{0} R.pair}

/-- For any single component, the same unitary Levi module is a
relative constituent of the induction from the refinement at this
component. The shifted infinitesimal parameter is unchanged. -/
theorem selected_component (a : ℝ)
    (b : (Uᵢ).Weight) (hb : (Uᵢ).Dominant (fun _ ↦ True) b) (hn : b ≠ 0)
    (hf : ((Uᵢ).atWeight b hb hn).compactGrading = C.diagonalElement (S).signedContent)
    (I : BottomLayerInput (Uᵢ) X)
    (hU : ((Uᵢ).atWeight b hb hn).ContainsLambdaAParabolic I.lambdaA)
    (Y : CorrespondingLeviDatum ((Uᵢ).atWeight b hb hn) X I.weight I.lambdaA)
    (c : (Uᵢ).Weight) (hc : (Uᵢ).Dominant (fun _ ↦ True) c) (hne : c ≠ 0)
    (hg : ((Uᵢ).atWeight c hc hne).compactGrading = C.diagonalElement (S).unitaryGrade)
    (hV : ((Uᵢ).atWeight c hc hne).ContainsLambdaAParabolic I.lambdaA)
    (Z : CorrespondingLeviDatum ((Uᵢ).atWeight c hc hne) X I.weight I.lambdaA) :
    ∃ (e : (Uᵢ).Weight) (he : (Uᵢ).Dominant (fun _ ↦ True) e) (he₀ : e ≠ 0),
      let Q' := (Uᵢ).projectedParameterParabolic b hb hn
      let Q₀ := (Uᵢ).projectedParameterParabolic e he he₀
      let Q := (Uᵢ).projectedParameterParabolic c hc hne
      let V₀ := (Uᵢ).atWeight e he he₀
      let V := (Uᵢ).atWeight c hc hne
      ∃ (W : CorrespondingLeviDatum V₀ X I.weight I.lambdaA)
        (N : NestedNormalizedParabolicData Q' Q₀) (M : NestedNormalizedParabolicData Q₀ Q),
        V₀.compactGrading = C.diagonalElement ((S).componentGrade a) ∧
        W.parameter + Q₀.rhoU = (Uᵢ).fineParameter I (ABPTV.theorem23 P) ∧
        RelativePacketSubquotient N V₀ (I.lambdaA - Q₀.rhoU.comp V₀.includeCompact)
          Y.inducing W.inducing ∧
        RelativePacketSubquotient M V (I.lambdaA - Q.rhoU.comp V.includeCompact)
          W.inducing Z.inducing := by
  have hq : (Uᵢ).includeCompact ((Uᵢ).projectedParameterCompactGrading b) =
      T.element (S).signedContent :=
    congrArg (Uᵢ).includeCompact hf
  have hv : (Uᵢ).includeCompact ((Uᵢ).projectedParameterCompactGrading c) =
      T.element (S).unitaryGrade :=
    congrArg (Uᵢ).includeCompact hg
  let H := T.element ((S).componentGrade a)
  let V := C.diagonalElement ((S).componentGrade a)
  have he (x : D.h) (hx : (Uᵢ).includeCompact x = H) : x = V :=
    T.embed.injective hx
  exact (Uᵢ).selected_between_projected I (ABPTV.theorem23 P) b hb hn hU Y c hc hne hV Z
      H (T.imaginary hD _) (T.real_root _)
      (fun γ hγ ↦ T.component_nonnegative a γ
        (hγ.trans_eq (congrArg (fun x ↦ (γ.val x).re) hq)))
      (fun γ hγ ↦ (T.component_unitary a γ hγ).trans_eq
        (congrArg (fun x ↦ (γ.val x).re) hv.symm)) (T.component_proper a L hd) (fun x ↦ x = V) he

end SectionEight.DiagonalChamber

end ClassicalFPP
