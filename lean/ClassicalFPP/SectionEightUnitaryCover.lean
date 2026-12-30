import AlgebraicFPP.ExteriorPositions
import ClassicalFPP.SectionEightUnitaryWeight

/-! Descent of the unitary changes through the common central kernel. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 910000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.PositiveChain
open StarCoordinates SectionSeven

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P} {n d : ℕ}
  {m : Fin n → ℤ} {hm : Antitone m} {hp : ∀ i j, m i % 2 = m j % 2}
  {v : Fin n → ℝ} (T : PositiveChain (Sites.ofWeight m hm hp) d v)
  (C : StarCoordinates D n)
variable [IsKilling ℂ (ℂ ⊗[ℝ] g)] [R : P.pairCoordinates.Presentation]
  {X : HC.{0} R.pair} {μ : CompactType A}
  {A₂ g₂ B : Type} [CommRing A₂] [HopfAlgebra ℝ A₂] [LieRing g₂] [LieAlgebra ℂ g₂]
  [CommRing B] [HopfAlgebra ℂ B]
  {P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂} [P₂.Presentation] {γ₂ : PairConjugation P₂}
  {W : Representations.{0} P₂} {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {U : BottomLayerCartan D Q}
  (I : ABPTV.BottomLayerInput U X) (hμ : I.lowestType = μ) (hη : I.weight = C.weight m)
  (real₁ : SectionFive.CompactRealization T.F.conjugation) (real₂ : SectionFive.CompactRealization γ₂)
  (irr : W.IsIrreducible) {σ : CompactType A₂} (occ : σ.Occurs W.coaction)

local notation "Z₀" => I.selectedLevi (ABPTV.theorem23 P)

include hμ hη real₁ real₂ irr occ in
/-- A single identification of the compact weights on the product of the
two factors suffices for every permitted unitary change. -/
theorem placed_of_cover
    (L : LeviCover (Q.leviPairConjugation U.realAdjoint)
      T.F.conjugation γ₂ (Z₀).inducing (T.F.representation T.B) W)
    (κ : Dual ℂ D.h)
    (S : ExteriorCartan U L.map.coordinates σ
      ((Z₀).lowestWeight - (T.factorWeight C T.B.lowestWeight + κ)))
    (hw : ∀ w hw, S.FirstHighest (T.F.compactType w hw) (T.factorWeight C w + κ)) :
    T.Placed C X μ := by
  refine ⟨real₁,?_⟩
  intro u i j ht _ ho hb
  have h₀ := hw T.B.lowestWeight T.valid.2.2.2.2.2.2
  have h₁ := hw (T.B.lowestWeight.shift u i j) ht
  have h := ExteriorCartan.covered_position (h23 := ABPTV.theorem23 P)
    I hμ hη real₁ real₂ irr occ L S h₀ h₁ ho hb
  rwa [add_sub_add_right_eq_sub,T.factorWeight_shift] at h

end ClassicalFPP.SectionEight.PositiveChain
