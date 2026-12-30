import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.UnitaryCompactBlock
import AlgebraicFPP.ExteriorPositions
import ClassicalFPP.SectionSevenPositive

/-! The positive blocks in Proposition 6.2 and Proposition 7.2.
The first and second factors of the selected Levi, their tangent
coordinates and the exterior highest line are fixed once for the
entire unitary block. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionThree ClassicalFPP.SectionFour ClassicalFPP.SectionFive
open ClassicalFPP.SectionSix ClassicalFPP.SectionSeven
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 3450
set_option quotPrecheck false

namespace ClassicalFPP

variable {a b ε δ : ℕ} {α : SectionSix.Weight a} {β : SectionSix.Weight b} {v : FullIndex a b ε δ → ℝ}
  {A₀ g₀ A₂ g₂ B : Type} [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀] [LieAlgebra ℝ g₀]
  [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing A₂] [HopfAlgebra ℝ A₂] [LieRing g₂] [LieAlgebra ℂ g₂]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation] {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {C : BottomLayerCartan D Q}
  {P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂} [P₂.Presentation] {γ₂ : PairConjugation P₂} {W : Representations.{0} P₂}
  {X : HC.{0} ρP.pair} {μ : CompactType A₀} {h23 : ABPTV.Theorem23Statement P}
  {e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h)}
  (I : ABPTV.BottomLayerInput C X) (hμ : I.lowestType = μ)
  (real₂ : CompactRealization γ₂) (irr : W.IsIrreducible)
  (σ : CompactType A₂) (occ : σ.Occurs W.coaction) (κ : Dual ℂ D.h)

include hμ real₂ irr occ in
theorem SectionSix.PositiveChain.located_of_product (T : PositiveChain α β ε δ v)
    (hη : I.weight = integralRows e α β) (real₁ : CompactRealization T.F.conjugation)
    (L : LeviProductPresentation (Q.leviPairConjugation C.realAdjoint)
      T.F.conjugation γ₂ (I.selectedLevi h23).inducing (T.F.representation T.d) W)
    (S : ExteriorCartan C L.coordinates.toBialgHom σ
      ((I.selectedLevi h23).lowestWeight -
        (orthogonalUnitaryWeight e T.rows.top T.rows.bottom T.d.lowestWeight + κ)))
    (hw : S.UnitaryWeights T.F e T.rows.top T.rows.bottom κ) :
    T.Located e X μ h23 := by
  refine ⟨real₁,?_⟩
  intro u i j ht ho
  have h₀ := hw T.d.lowestWeight T.valid.2.2.2.2.2.2
  have h₁ := hw (T.d.lowestWeight.shift u i j) ht
  have h := ExteriorCartan.ordinary_position (h23 := h23) I hμ hη real₁ real₂ irr occ L S h₀ h₁
  rwa [add_sub_add_right_eq_sub, T.rows.unitary_shift] at h

include hμ real₂ irr occ in
theorem SectionSeven.Chain.located_of_cover (T : Chain α β ε δ v)
    (hη : I.weight = spinRows e α β) (real₁ : CompactRealization T.F.conjugation)
    (L : LeviCover (Q.leviPairConjugation C.realAdjoint)
      T.F.conjugation γ₂ (I.selectedLevi h23).inducing (T.F.representation T.d) W)
    (S : ExteriorCartan C L.map.coordinates σ
      ((I.selectedLevi h23).lowestWeight -
        (orthogonalUnitaryWeight e T.rows.top T.rows.bottom T.d.lowestWeight + κ)))
    (hw : S.UnitaryWeights T.F e T.rows.top T.rows.bottom κ) :
    T.Located e X μ h23 := by
  refine ⟨real₁,?_⟩
  intro u i j ht ho
  have h₀ := hw T.d.lowestWeight T.valid.2.2.2.2.2.2
  have h₁ := hw (T.d.lowestWeight.shift u i j) ht
  obtain ⟨_,hb,_⟩ := T.normalized.2.1
  have h := ExteriorCartan.covered_position (h23 := h23) I hμ hη real₁ real₂ irr occ L S h₀ h₁ hb ho
  rwa [add_sub_add_right_eq_sub, T.rows.unitary_shift] at h

end ClassicalFPP
