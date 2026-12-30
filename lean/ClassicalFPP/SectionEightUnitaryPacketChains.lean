import ClassicalFPP.SectionEightComponentTensorPlacement
import ClassicalFPP.SectionEightComponentInducing
import ClassicalFPP.SectionEightComponentDatum
import ClassicalFPP.SectionEightChainEstimates

/-! The unitary chains of a normalized relative constituent. -/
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
  (I : ABPTV.BottomLayerInput V X)
  {d : ℕ} {t : ℤ} {v : Fin n → ℝ} [Nontrivial (Fin n)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
  {F' : Type} [CommRing F'] [HopfAlgebra ℂ F']
  {Q' : ProperThetaStableParabolic P F'} [Q'.ambientPair.Presentation]
  (U : BottomLayerCartan D Q') (N : NestedNormalizedParabolicData Q' Q)
local notation "Z₀" => I.selectedLevi (ABPTV.theorem23 P)
local notation "α₀" => realCoordinateWeightMap (StarCoordinates.basis C) (Sites.signedContent (S))

namespace StarCoordinates

include hD hg in
/-- Recovery and placement of all the positive unitary factors of
the prescribed relative constituent. -/
theorem unit_chains_of_packet
    (K : CompactRealization A) (hk : ∀ z : ℂ ⊗[ℝ] A, z*z = z → z = 0 ∨ z = 1)
    (sel : C.UnitaryPacketSelection)
    (L : Longest (S) d t) (ho : StrictAnti (S).val)
    (hμ : I.lowestType = μ) (hη : I.weight = C.weight m)
    (hH : ∃ H, HermitianOn R X H)
    (hf : U.compactGrading = C.diagonalElement (S).signedContent)
    (T : Representations.{0} Q'.leviPair) (φ : Module.Dual ℂ Q'.C.h)
    (hT : InLeviAdmissiblePacket U ((α₀) - Q'.rhoU.comp U.includeCompact) T)
    (hφ : Q'.HasLeviInfinitesimalCharacter T φ) (hr : φ ∈ Q'.C.rootSystem.rootSpan ℝ)
    (hZ : RelativePacketSubquotient N V ((α₀) - Q.rhoU.comp V.includeCompact) T (Z₀).inducing)
    (ν : Module.Dual ℂ D.h)
    (hν : (φ + Q'.rhoU).comp U.includeCompact = ν + Q.rhoU.comp V.includeCompact)
    (hs : SymmetricDifferences (S).content (fun i ↦
      C.oriented (S) (ν + Q.rhoU.comp V.includeCompact) i - (S).content i))
    (hv : ∀ i, let w := C.oriented (S) (ν + Q.rhoU.comp V.includeCompact) i; |v i| = |w| ∧
      (0 < Longest.height (S) d i → v i = w)) :
    C.UnitChains X μ L v := by
  intro i hi
  let a := |(S).unitaryGrade i|
  have ha : 0 < a := (S).positive_grade hi
  let u := (S).rowTwist a ha i
  have hξ : C.weight m = (Z₀).lowestWeight + V.noncompactShift :=
    hη.symm.trans (Z₀).weight_shift
  have he := C.shifted_lowest_at_component V (Z₀).lowestWeight hm hp hξ
  obtain ⟨B,hB,hw,hc⟩ := C.component_datum V (S) hg a ha (Z₀).lowestWeight ν he ho i hs
  have hd := C.component_inducing V (S) hg a ha U hf φ (Z₀).lowestWeight ν he hν u B hB hw hc hr
  have hb : ∃ H : (Z₀).inducing.InvariantHermitianForm (Q.leviPairConjugation V.realAdjoint),
      H.toForm.Nondegenerate := by
    obtain ⟨H,hH⟩ := hH
    exact (I.selectedLevi_hermiticity (ABPTV.theorem23 P)).mp
      ⟨coordinateForm R X H hH,hH.2.2⟩
  have hsel := sel (m := m) (hm := hm) (hp := hp) U V N hf hg T (Z₀).inducing
    φ (Z₀).lowestType (Z₀).lowestWeight hT hφ hr hZ (Z₀).irreducible
    (Z₀).harishChandra hb (Z₀).lowest hξ a ha i rfl B hB hw hd
  exact C.placement_of_constituent hD V hg a ha I K hk hμ hη hH
    ν u B hB hw hc hsel hv i rfl hi

end StarCoordinates

end ClassicalFPP.SectionEight
