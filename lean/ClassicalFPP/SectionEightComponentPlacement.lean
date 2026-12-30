import ClassicalFPP.SectionEightComponentExterior
import ClassicalFPP.SectionEightComponentSpectrum
import ClassicalFPP.SectionEightComponentChain
import ClassicalFPP.SectionEightUnitaryCover
import AlgebraicFPP.UnitaryFactorSelection

/-! Placement of an oriented unitary factor on the selected module. -/
noncomputable section
open Langlands.HarishChandra Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open CompactFactor SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P} {n : ℕ}
  (C : StarCoordinates D n) (hD : D.HasKillingNorm)
  {m : Fin n → ℤ} {hm : Antitone m} {hp : ∀ i j, m i % 2 = m j % 2}
  [R : P.pairCoordinates.Presentation] {X : HC.{0} R.pair} {μ : CompactType A}
local notation "S" => Sites.ofWeight m hm hp
open SectionFour SectionSeven ABPTV
variable {F : Type} [CommRing F] [HopfAlgebra ℂ F]
  {Q : ProperThetaStableParabolic P F} [Q.ambientPair.Presentation] (V : BottomLayerCartan D Q)
  (hg : V.compactGrading = C.diagonalElement (Sites.ofWeight m hm hp).unitaryGrade)
  (a : ℝ) (ha : 0 < a)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "p₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade (S)) a)
local notation "q₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade (S)) (-a))
local notation "Π₁" => Sites.componentSupport (S) a
local notation "L₀" => CompactFactor.block (StarCoordinates.phi C) (Π₁) ((ProperThetaStableParabolic.grading Q) : 𝔤)
local notation "L₂" => CompactFactor.block (StarCoordinates.phi C) (Π₁)ᶜ ((ProperThetaStableParabolic.grading Q) : 𝔤)

namespace StarCoordinates

variable (I : ABPTV.BottomLayerInput V X)
  {A₁ A₂ : Type} [CommRing A₁] [HopfAlgebra ℝ A₁] [CommRing A₂] [HopfAlgebra ℝ A₂]
  {g₁ g₂ : Type} [LieRing g₁] [LieAlgebra ℂ g₁] [LieRing g₂] [LieAlgebra ℂ g₂]
  {M : GKCoordinates (ℂ ⊗[ℝ] A₁) g₁} [M.Presentation]
  {N : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂} [N.Presentation]
  {γ₁ : PairConjugation M} {γ₂ : PairConjugation N}
  {Y : Representations.{0} M} {W : Representations.{0} N}
  {d : ℕ} {v : Fin n → ℝ}
local notation "Z₀" => I.selectedLevi (ABPTV.theorem23 P)

/-- The factor selected on the covering Levi supplies every required
change of the two unitary rows on this component. -/
theorem component_placement
    (hμ : I.lowestType = μ) (hη : I.weight = C.weight m)
    (hH : ∃ H, HermitianOn R X H)
    (L : LeviCover (Q.leviPairConjugation V.realAdjoint) γ₁ γ₂ (Z₀).inducing Y W)
    (k₁ : SectionFive.CompactRealization γ₁) (k₂ : SectionFive.CompactRealization γ₂)
    (hc₁ : ∀ x : ℂ ⊗[ℝ] A₁, x*x = x → x = 0 ∨ x = 1)
    (hc₂ : ∀ x : ℂ ⊗[ℝ] A₂, x*x = x → x = 0 ∨ x = 1)
    (hi₁ : Function.Injective M.inclusion) (hi₂ : Function.Injective N.inclusion)
    (hirr : W.IsIrreducible)
    (e : g₁ ≃ₗ⁅ℂ⁆ (L₀)) (f : g₂ ≃ₗ⁅ℂ⁆ (L₂))
    (hl : ∀ x y, (L.map.lie (x,y)).val = (e x).val + (f y).val)
    (ν : Module.Dual ℂ D.h) (u : ℝ) (B : UnitaryBlockDatum p₀ q₀) (hB : B.IsValid)
    (hw : B.lowestWeight = C.componentWeight (S) a (Z₀).lowestWeight u)
    (hc : B.LabelledCharacter (C.componentParameter (S) a ν u))
    (sel : UnitaryFactorSelection γ₁ (e.trans (C.unitaryLie V (S) hg a ha)) u B hB Y)
    (hv : ∀ i, let w := C.oriented (S) (ν + Q.rhoU.comp V.includeCompact) i; |v i| = |w| ∧ (0 < Longest.height (S) d i → v i = w))
    (i : Fin n) (hi : |(S).unitaryGrade i| = a) (hi' : 0 < Longest.height (S) d i) :
    ∃ T : PositiveChain (S) d v, T.Contains i ∧ T.Placed C X μ := by
  obtain ⟨H,hH⟩ := hH
  obtain ⟨b,hb⟩ := (I.selectedLevi_hermiticity (ABPTV.theorem23 P)).mp
    ⟨coordinateForm R X H hH,hH.2.2⟩
  obtain ⟨F₁,L',hl',pts,highest,hF,H₁,hH₁⟩ := sel.on_cover k₁ L (Z₀).irreducible b hb
  have he := C.shifted_lowest_at_component V (Z₀).lowestWeight hm hp
    (hη.symm.trans (Z₀).weight_shift)
  obtain ⟨_,τ,_,_,hτ,E,hE⟩ := C.component_exterior V (S) hg a ha L' pts k₂ hc₁ hc₂ hi₁ hi₂
    e f (by rw [hl']; exact hl) (Z₀).lowestType (Z₀).lowestWeight (Z₀).lowest.1
    (Z₀).lowest.2.1 he u B.lowestWeight hw
  have ht := C.unitary_top_site V (S) hg a ha (Z₀).lowestWeight he u B hw
  have hr := C.unitary_bottom_site V (S) hg a ha (Z₀).lowestWeight he u B hw
  have hs := C.component_spectrum V (S) hg a ha (Z₀).lowestWeight ν he u B hB hw hc
  let δ := (S).componentTrace a ha - u
  let T := (S).componentChain a ha B δ hB ht hr ⟨i,hi⟩ hv hs F₁ hF H₁ hH₁
  refine ⟨T,(S).component_contains a ha B δ hB ht hr ⟨i,hi⟩ hv hs F₁ hF H₁ hH₁ i hi hi',?_⟩
  exact T.placed_of_cover C I hμ hη pts k₂ hirr hτ L' (C.componentTwist (S) a u)
    E (fun w h ↦ hE _ _ (highest w h))

end StarCoordinates

end ClassicalFPP.SectionEight
