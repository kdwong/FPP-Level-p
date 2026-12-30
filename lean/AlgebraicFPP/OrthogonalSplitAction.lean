import SharedGK.Modules.Basic
import AlgebraicFPP.HCRealPointHermitianPairForm
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.OrthogonalHermitianZero
import ClassicalFPP.SectionSixOddSplitFactor
import ClassicalFPP.SectionSevenCoveredForms

/-! The odd split factor in a selected Levi. The same proof
applies to a direct product and to a product covering. The
Hermitian condition is inherited from the ambient module. -/

noncomputable section
open Langlands.HarishChandra
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option Elab.async false
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

open Module LieAlgebra SectionFive SectionSeven SectionThree
set_option quotPrecheck false

variable {B g : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation] {Γ : PairConjugation P} {Z : Representations.{0} P}

section Factor
variable {A₁ g₁ : Type} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [LieRing g₁] [LieAlgebra ℂ g₁]
  {P₁ : GKCoordinates (ℂ ⊗[ℝ] A₁) g₁} [P₁.Presentation]
  {γ₁ : PairConjugation P₁} {J : Representations.{0} P₁}

/-- A factor of the given Levi representation, possibly after
pullback through the covering product. -/
inductive IsOrthogonalFactor (Γ : PairConjugation P) (Z : Representations.{0} P)
    (γ₁ : PairConjugation P₁) (J : Representations.{0} P₁) : Prop where
  | product (L : IsLeviFactor Γ Z γ₁ J)
  | cover {A₂ g₂ : Type} [CommRing A₂] [HopfAlgebra ℝ A₂]
      [LieRing g₂] [LieAlgebra ℂ g₂] {P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂} [P₂.Presentation]
      {γ₂ : PairConjugation P₂} {W : Representations.{0} P₂}
      (L : LeviCover Γ γ₁ γ₂ Z J W)

theorem IsOrthogonalFactor.hermitian (L : IsOrthogonalFactor Γ Z γ₁ J)
    (hZ : Z.IsIrreducible) (b : Z.InvariantHermitianForm Γ) (hb : b.toForm.Nondegenerate)
    (hJ : J.IsIrreducible) (ha : HasFiniteMultiplicities J.coaction)
    (real : CompactRealization γ₁) :
    ∃ F : J.InvariantHermitianForm γ₁, F.toForm.Nondegenerate := by
  cases L with
  | product L => exact L.hermitian hZ b hb hJ ha real
  | cover L =>
    have hn : b.toForm ≠ 0 := by
      intro he
      let _ := hZ.1
      obtain ⟨x, hx⟩ := exists_ne (0 : Z.V)
      exact hx (hb.1 x fun y ↦ by rw [he]; rfl)
    exact L.factor_form b hn hJ ha real

end Factor

namespace IntegralDatum
local notation "splitLie" n => SignatureRealLieAlgebra (Fin 1) (Fin n) (Fin 1) (Fin n)

/-- The identifications from the real orthogonal parameter dictionary
in odd split rank. For the split torus one reads its infinitesimal
scalar on the inducing module. In higher rank one identifies the
Harish--Chandra module of the split factor and its infinitesimal
character. No Hermitian form on that factor is specified. -/
inductive OddSplitAction (R : IntegralDatum) (Γ : PairConjugation P) (Z : Representations.{0} P) :
    Prop where
  | torus (hc : R.c = 1) (i : Fin R.f)
      (A : g) (hA : Γ.lie A = A) (t : ℝ) (hi : |t| = R.x i)
      (act : ∀ v, Z.action A v = (t : ℂ) • v)
  | orthogonal {A B' : Type} [CommRing A] [HopfAlgebra ℝ A]
      [CommRing B'] [HopfAlgebra ℂ B']
      {n : ℕ} (hn : 0 < n) (hc : R.c = 2 * n + 1)
      [FiniteDimensional ℝ (splitLie n)] [IsSemisimple ℝ (splitLie n)]
      [IsKilling ℂ (ℂ ⊗[ℝ] splitLie n)]
      (P' : CartanPair A (splitLie n)) [ρP' : P'.pairCoordinates.Presentation]
      (hθ : P'.theta = signatureRealCartan (Fin 1) (Fin n) (Fin 1) (Fin n))
      (D : CompactWeightData P') (Q : ProperThetaStableParabolic P' B') [Q.ambientPair.Presentation]
      (C : BottomLayerCartan D Q)
      (hD : D.h = signatureStandardCompactCartan (Fin 1) (Fin n) (Fin 1) (Fin n) P')
      (hP : P'.AdjointDefinedOverReal)
      (J : HC.{0} ρP'.pair) (hirr : (ABPTV.inCoordinates ρP' J).IsIrreducible)
      (L : IsOrthogonalFactor Γ Z (P'.pairCoordinatesConjugation hP) (ABPTV.inCoordinates ρP' J))
      (points : CompactRealization (P'.pairCoordinatesConjugation hP))
      (Λ : Q.C.DominantRealParameter) (hχ : Langlands.RealCoveringGroups.HasInfinitesimalCharacter J.obj.lieAction Λ.centralCharacter)
      (e : R.Index ≃ ((Fin n ⊕ Fin n) ⊕ (Fin 1 × Fin 1)))
      (spectrum : R.Character fun i ↦
        ((signatureOriginalFullCartanDualBasis (Fin 1) (Fin n) (Fin 1) (Fin n)
          P' hθ D Q C hD).repr Λ.val.val (e i)).re)

open private ClassicalFPP.SectionSix.IntegralDatum.zero_of_character_equiv
  from ClassicalFPP.SectionSixOddSplitFactor

theorem OddSplitAction.zero {R : IntegralDatum} (h : R.OddSplitAction Γ Z)
    (hZ : Z.IsIrreducible) (H : Z.InvariantHermitianForm Γ) (hH : H.toForm.Nondegenerate) :
    R.SplitZero := by
  cases h with
  | torus hc i A hA t hi act =>
    have he := real_scalar_zero hZ H hH A hA t act
    exact fun _ _ ↦ ⟨i, by rw [← hi, he, abs_zero]⟩
  | orthogonal hn hc P' hθ D Q C hD hP J hirr L points Λ hχ e spectrum =>
    obtain ⟨F, hF⟩ := L.hermitian hZ H hH hirr (ABPTV.admissible _ J) points
    have hz := signature_hermitian_zero (X := J) hθ C hD rfl rfl hirr
      (ABPTV.InvariantHermitianForm.ofPairForm J hP F) hF Λ hχ Λ.val.val hχ
    exact ClassicalFPP.SectionSix.IntegralDatum.zero_of_character_equiv e _ spectrum hz

end IntegralDatum

section Selected
variable {A g₀ : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g₀] [LieAlgebra ℝ g₀]
  [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  {P₀ : CartanPair A g₀} [ρP₀ : P₀.pairCoordinates.Presentation] {D : CompactWeightData P₀}
  {Q : ProperThetaStableParabolic P₀ B} [Q.ambientPair.Presentation] {C : BottomLayerCartan D Q} {X : HC.{0} ρP₀.pair}

theorem selected_odd_zero (I : ABPTV.BottomLayerInput C X) (h23 : ABPTV.Theorem23Statement P₀)
    (H : ABPTV.InvariantHermitianForm ρP₀ X) (hH : H.Nondegenerate) (R : IntegralDatum)
    (h : R.d = 0 → R.c % 2 = 1 → R.OddSplitAction
      (Q.leviPairConjugation C.realAdjoint) (I.selectedLevi h23).inducing) :
    R.SplitZero := by
  intro hd hc
  obtain ⟨b, hb⟩ := (I.selectedLevi_hermiticity h23).mp ⟨H, hH⟩
  exact (h hd hc).zero (I.selectedLevi h23).irreducible b hb hd hc

end Selected
end ClassicalFPP.SectionSix
