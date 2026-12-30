import ClassicalFPP.SectionEightComponentSpectrum
import ClassicalFPP.SectionEightComponentRelativeTrace
import ClassicalFPP.SectionEightFineShift
import ClassicalFPP.SectionEightRadicalShift
import ClassicalFPP.PairedRealSpan
import AlgebraicFPP.UnitaryInducingCharacter

/-! Restriction of the actual fine inducing character to each general linear block in the unitary component. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P} {n : ℕ}
  (C : StarCoordinates D n) (hD : D.HasKillingNorm)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "σ" => complexificationConjugation g
local notation "opp" => opposite (n := n)
local notation "R" => orthogonalPairingRootVector (opp) opposite_twice
open SectionFour
variable {F : Type} [CommRing F] [HopfAlgebra ℂ F]
  {Q : ProperThetaStableParabolic P F} (V : BottomLayerCartan D Q)
  (S : Sites (Fin n)) (hg : V.compactGrading = C.diagonalElement S.unitaryGrade)
  (a : ℝ) (ha : 0 < a)
local notation "p₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) a)
local notation "q₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) (-a))
local notation "t₀" => contentLevelIndex (Sites.unitaryGrade S) a
local notation "b₀" => contentNegativeLevelIndex (Sites.unitaryGrade S) a

namespace StarCoordinates
variable {F' : Type} [CommRing F'] [HopfAlgebra ℂ F']
  {Q' : ProperThetaStableParabolic P F'} (U : BottomLayerCartan D Q')
  (hf : U.compactGrading = C.diagonalElement S.signedContent)
  (φ : Module.Dual ℂ Q'.C.h)
local notation "idx" => Sites.componentIndex S a
local notation "I₀" => Fin p₀ ⊕ Fin q₀
local notation "e₁" => StarCoordinates.fineBasis C U S
local notation "d₁" => Sites.signedContent S

theorem fine_real_entry (hr : φ ∈ Q'.C.rootSystem.rootSpan ℝ) (i : Fin n) :
    ((e₁).dualBasis.repr φ i).im = 0 := by
  rw [C.fineBasis_repr,C.repr_restrict]
  have h := typeD_real_coordinate Q'.C.rootSystem (C.fullBasis U) (C.full_root_range U) hr i
  simp [Complex.mul_im,h]

variable (ξ ν : Module.Dual ℂ D.h)
  (he : ξ + 2 • V.leviRhoCompact = C.weight S.val - 2 • (Q.rhoU.comp V.includeCompact))
  (hp : (φ + Q'.rhoU).comp U.includeCompact = ν + Q.rhoU.comp V.includeCompact)
  (u : ℝ)
  (B : UnitaryBlockDatum (contentLevelIndexSet S.unitaryGrade a).card
    (contentLevelIndexSet S.unitaryGrade (-a)).card)
  (hB : B.IsValid) (hw : B.lowestWeight = C.componentWeight S a ξ u)
  (hc : B.LabelledCharacter (C.componentParameter S a ν u))
local notation "δ₀" => (Sites.componentTrace S a ha - u)
local notation "r₀" => Sites.componentShift S a ha (δ₀)

include hg ha hf hp in
theorem relative_entry (j : I₀) :
    ((e₁).dualBasis.repr φ ((idx) j)).re +
      (levelTrace (d₁) (S.content ((idx) j)) / 2).re - S.componentTrace a ha / 2 =
        C.oriented S ν ((idx) j) := by
  have ht (i : Fin n) :
      ((e₁).dualBasis.repr (φ + Q'.rhoU) i).re =
        C.oriented S (ν + Q.rhoU.comp V.includeCompact) i := by
    rw [C.fineBasis_repr,hp]
    simp [oriented,Complex.mul_re]
  have h := ht ((idx) j)
  rw [map_add,Finsupp.add_apply,Complex.add_re,C.fine_radical_restore U S hf,
    Sites.fineCentre,sub_sub_cancel] at h
  have hs := C.oriented_radical V S hg a ha j
  simp only [oriented,map_add,Finsupp.add_apply,Complex.add_re,mul_add] at h hs ⊢
  linarith only [h,hs]

include hg ha hf he hp hB hw hc in
theorem component_inducing (hr : φ ∈ Q'.C.rootSystem.rootSpan ℝ) :
    B.InducingCharacter u (fun j ↦ (e₁).dualBasis.repr φ ((idx) j)) := by
  refine B.inducingCharacter_of_real u _ (fun i ↦ C.fine_real_entry S U φ hr _) _ hc ?_
  intro e hm j
  obtain ⟨ht,hb⟩ := S.component_centres a ha B (δ₀) hB
    (C.unitary_top_site V S hg a ha ξ he u B hw)
    (C.unitary_bottom_site V S hg a ha ξ he u B hw)
  have hidx (i : I₀) : S.content ((idx) i) =
      (B.block (Sum.elim B.topBlock B.bottomBlock i)).content - (r₀) := by
    cases i with
    | inl i => exact ht i
    | inr i => exact hb i
  have ht' := S.relative_trace a ha B hB e (r₀) (fun i ↦ by rw [hidx,hm]) j
  have ht'' := congrArg (fun z : ℂ ↦ (z / 2).re) ht'
  rw [sub_div,Complex.sub_re,mul_div_cancel_left₀ _ (by norm_num : (2 : ℂ) ≠ 0),
    Complex.ofReal_re,show ((S.componentTrace a ha : ℂ) / 2).re = S.componentTrace a ha / 2 by
      rw [show (S.componentTrace a ha : ℂ) / 2 = ((S.componentTrace a ha / 2 : ℝ) : ℂ) by push_cast <;> rfl,
        Complex.ofReal_re]] at ht''
  change ((e₁).dualBasis.repr φ ((idx) (e j))).re + B.rhoRadical j.1 + u =
    C.oriented S ν ((idx) (e j)) + u
  rw [← C.relative_entry V S hg a ha U hf φ ν hp (e j)]
  linarith only [ht'']

end StarCoordinates

end ClassicalFPP.SectionEight
