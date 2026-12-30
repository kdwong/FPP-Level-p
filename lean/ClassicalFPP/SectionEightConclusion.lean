import ClassicalFPP.SectionEightWhole
import ClassicalFPP.SectionEightChainEstimates
import ClassicalFPP.SectionEightBottom
import ClassicalFPP.SectionEightSelected

/-! The two cases of the first-level argument for the quaternionic orthogonal groups. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open CategoryTheory Langlands.HarishChandra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2400
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open ABPTV SectionFive RationalComodule

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation] {D : CompactWeightData P} {n : ℕ}

  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  {X : Langlands.HarishChandra.HC.{0} ρP.pair} {μ : CompactType A₀}
  {m : Fin n → ℤ} {hm : Antitone m} {hp : ∀ i j, m i % 2 = m j % 2}
  {d δ r : ℕ} {t ε : ℤ}
open SectionThree SectionSix SectionSix.IntegralDatum
namespace StarCoordinates
variable (C : StarCoordinates D n) {x : Fin r → ℝ}
local notation "S" => Sites.ofWeight m hm hp
local notation "twist₀" => (t:ℝ)/2
variable [Nontrivial (Fin n)]
  {B : Type} [CommRing B] [HopfAlgebra ℂ B] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  (T : BottomLayerCartan D Q)
  {ψ : Module.Dual ℂ Q.C.h}
local notation "v₀" => fun i : Fin n ↦ ((C.foldedBasis T).repr ψ i).re

/-- The proper-parabolic case before induction in stages. -/
theorem interval_alternative
    (L : Longest (S) d t)
    (hlow : D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρP X).coaction μ)
    (hμ : D.IsHighestWeight μ (C.weight m))
    (H : ABPTV.InvariantHermitianForm (P := P) ρP X) (hH : H.Nondegenerate)
    (e : Fin r ⊕ (Fin r ⊕ Fin δ) ≃ Fin d) (hδ : δ ≤ 1)
    (hx : Antitone x) (hn : ∀ i, 0 ≤ x i)
    (ha : ∀ j, |(v₀) (L.index (e j))| = entry x δ (twist₀) j)
    (pos : 2 ≤ d → ∀ ε, Permitted (S) d t ε → PlanePosition D X μ (C.weight m)
      (C.weight (newRow (S) m d t ε)) x δ (twist₀) (ε:ℝ))
    (ch : C.UnitChains X μ L (v₀))
    (Λ : Q.C.DominantRealParameter) (hc : Q.C.centralCharacter ψ = Q.C.centralCharacter Λ.val.val)
    (hout : Λ.OutsideFPP) :
    IndefiniteOn H.toForm (ABPTV.firstLevel ρP D X) ∨ Separated (Longest.height (S) d) (v₀) := by
  by_cases hsig : IndefiniteOn H.toForm (ABPTV.firstLevel ρP D X)
  · exact .inl hsig
  have un (ℓ h : ℝ) (gap : AbsoluteSpectralGap (Set.range fun i ↦ |(v₀) i|) ℓ h)
      (low : ∀ j, |(v₀) (L.index (e j))| ≤ ℓ) : PositiveBounds (Longest.height (S) d) (v₀) ℓ h := by
    apply C.ordinary_bound L T.ambientPoints T.ambientConnected H hH hlow hμ ch hsig ℓ h gap
    intro j
    obtain ⟨k,rfl⟩ := e.surjective j
    exact low k
  have steps (positive : ∀ i, 0 < (Longest.height (S) d) i) (_ : r = 0) : UnitSteps (v₀) :=
    C.terminal_steps L T.ambientPoints T.ambientConnected H hH hlow hμ ch hsig positive
  let R := L.spectrum (v := (v₀)) e hδ hn ha
  rcases C.character_alternatives T (ω := ψ) R un steps Λ hc hout with sep|⟨M,hI⟩
  · exact .inr sep
  left
  exact C.residual_indefinite T.ambientPoints T.ambientConnected H hH hlow hμ L e hx hn pos hI

/-- The proper-parabolic case. The ordinary and terminal estimates on
the unitary blocks refer to the shifted parameter of the Levi object
provided by Theorem 2.3. -/
theorem proper_interval
    (L : Longest (S) d t)
    (hX : (ABPTV.inCoordinates (P := P.pairCoordinates) ρP X).IsIrreducible) (hlow : D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρP X).coaction μ)
    (hμ : D.IsHighestWeight μ (C.weight m))
    (hz : T.Dominant (fun _ ↦ True) (C.weight m + 2 • D.rho))
    (hg : ∀ i, (C.coords T.compactGrading i).re =
      if i ∈ Set.range L.index then 0 else (S).signedContent i)
    (hψ : ψ = ((C.intervalInput T L hX hlow hμ hz hg).selectedLevi (ABPTV.theorem23 P)).parameter + Q.rhoU)
    (H : ABPTV.InvariantHermitianForm (P := P) ρP X) (hH : H.Nondegenerate)
    (e : Fin r ⊕ (Fin r ⊕ Fin δ) ≃ Fin d) (hδ : δ ≤ 1)
    (hx : Antitone x) (hn : ∀ i, 0 ≤ x i)
    (ha : ∀ j, |(v₀) (L.index (e j))| = entry x δ (twist₀) j)
    (pos : 2 ≤ d → ∀ ε, Permitted (S) d t ε → PlanePosition D X μ (C.weight m)
      (C.weight (newRow (S) m d t ε)) x δ (twist₀) (ε:ℝ))
    (ch : C.UnitChains X μ L (v₀))
    (hs : SingularizationAt X Q ψ)
    (hi : ∀ {B' : Type} [CommRing B'] [HopfAlgebra ℂ B']
      (Q' : ProperThetaStableParabolic P B') [Q'.ambientPair.Presentation], GoodRangeInductionIrreducibilityStatement Q')
    (Λ : Q.C.DominantRealParameter) (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (hno : ¬ ABPTV.HasProperWeaklyGoodRangeRealization ρP X) (hout : Λ.OutsideFPP) :
    IndefiniteOn H.toForm (ABPTV.firstLevel ρP D X) := by
  letI : Nontrivial X.obj.V := hX.1
  obtain ⟨v,hv⟩ := exists_ne (0 : X.obj.V)
  have hc : Q.C.centralCharacter ψ = Q.C.centralCharacter Λ.val.val := by
    rw [hψ]
    apply AlgHom.ext
    intro z
    apply smul_left_injective ℂ hv
    exact (((C.intervalInput T L hX hlow hμ hz hg).selectedLevi
      (ABPTV.theorem23 P)).character_shift z v).symm.trans (hχ z v)
  refine (C.interval_alternative T L hlow hμ H hH e hδ hx hn ha pos ch Λ hc hout).resolve_right fun sep ↦ hno ?_
  have he (i) : |(C.coords T.compactGrading i).re| = (Longest.height (S) d) i := by
    rw [hg,Longest.height,L.contracted_radius]
    split <;> simp [(S).abs_signed]
  exact (realization_of_separation (C.foldedBasis T) (C.folded_root_range T) ψ
    (Longest.height (S) d) (fun _ ↦ abs_nonneg _)
    (fun i ↦ (C.folded_height T i).trans (he i)) (fun a _ ↦ C.cut T _ a)
    hX hs hi sep).2

end StarCoordinates
end ClassicalFPP.SectionEight
