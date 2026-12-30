import ClassicalFPP.SectionSixPositiveChains
import AlgebraicFPP.HCHermitianCriterion
import AlgebraicFPP.HCRealPointHermitianPairForm
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionSixLeviFactorForm
import ClassicalFPP.SectionSixOddHermitian
import ClassicalFPP.SectionSixRetainedCoordinates

/-! Hermiticity of the retained split factor, including SO₀(1,1). -/

noncomputable section
open Langlands.HarishChandra
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option Elab.async false
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

open Module LieAlgebra SectionFive
set_option quotPrecheck false

variable {B g : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation] {Γ : PairConjugation P} {Z : Representations.{0} P}

/-- A real infinitesimal scalar on a Hermitian joint module vanishes. -/
theorem real_scalar_zero (hZ : Z.IsIrreducible)
    (H : Z.InvariantHermitianForm Γ) (hH : H.toForm.Nondegenerate)
    (A : g) (hA : Γ.lie A = A) (t : ℝ) (ht : ∀ v, Z.action A v = (t : ℂ) • v) :
    t = 0 := by
  let _ := hZ.1
  obtain ⟨v, hv⟩ := exists_ne (0 : Z.V)
  obtain ⟨w, hw⟩ := not_forall.mp (mt (hH.1 v) hv)
  have e := H.lieInvariant A v w
  rw [hA, ht v, ht w, map_smulₛₗ, LinearMap.smul_apply, map_neg, map_smul,
    starRingEnd_apply, Complex.star_def, Complex.conj_ofReal, smul_eq_mul] at e
  have h : (t : ℂ) * H.toForm v w = 0 := by linear_combination e / 2
  exact_mod_cast (mul_eq_zero.mp h).resolve_right hw

namespace IntegralDatum
local notation "splitLie" n => SignatureRealLieAlgebra (Fin 1) (Fin n) (Fin 1) (Fin n)

/-- The identifications from the real orthogonal parameter dictionary
in odd split rank. For the split torus one reads its infinitesimal
scalar on the inducing module. In higher rank one identifies the
Harish--Chandra module of the split factor and its infinitesimal
character. No Hermitian form on that factor is specified. -/
inductive OddSplitFactor (R : IntegralDatum) (Γ : PairConjugation P) (Z : Representations.{0} P) :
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
      (L : IsLeviFactor Γ Z (P'.pairCoordinatesConjugation hP) (ABPTV.inCoordinates ρP' J))
      (points : CompactRealization (P'.pairCoordinatesConjugation hP))
      (h24 : ABPTV.HermitianCriterionStatement.{0,0,0} P')
      (Λ : Q.C.DominantRealParameter) (hχ : Langlands.RealCoveringGroups.HasInfinitesimalCharacter J.obj.lieAction Λ.centralCharacter)
      (e : R.Index ≃ ((Fin n ⊕ Fin n) ⊕ (Fin 1 × Fin 1)))
      (spectrum : R.Character fun i ↦
        ((signatureOriginalFullCartanDualBasis (Fin 1) (Fin n) (Fin 1) (Fin n)
          P' hθ D Q C hD).repr Λ.val.val (e i)).re)

private theorem zero_of_character_equiv {I : Type} {R : IntegralDatum}
    (e : R.Index ≃ I) (v : I → ℂ)
    (hs : R.Character fun j ↦ (v (e j)).re) (hz : ∃ i, v i = 0) : R.SplitZero := by
  obtain ⟨i, hi⟩ := hz
  apply hs.splitZero
  exact fun _ _ ↦ ⟨e.symm i, by rw [e.apply_symm_apply, hi]; rfl⟩

theorem OddSplitFactor.zero {R : IntegralDatum} (h : R.OddSplitFactor Γ Z)
    (hZ : Z.IsIrreducible) (H : Z.InvariantHermitianForm Γ) (hH : H.toForm.Nondegenerate) :
    R.SplitZero := by
  cases h with
  | torus hc i A hA t hi act =>
    have he := real_scalar_zero hZ H hH A hA t act
    exact fun _ _ ↦ ⟨i, by rw [← hi, he, abs_zero]⟩
  | orthogonal hn hc P' hθ D Q C hD hP J hirr L points h24 Λ hχ e spectrum =>
    obtain ⟨F, hF⟩ := L.hermitian hZ H hH hirr (ABPTV.admissible _ J) points
    have hz := signature_odd_hermitian_zero hθ C hD rfl rfl h24 hirr
      (ABPTV.InvariantHermitianForm.ofPairForm J hP F) hF Λ hχ Λ.val.val hχ
    exact zero_of_character_equiv e _ spectrum hz

end IntegralDatum

section Selected
variable {A g₀ : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g₀] [LieAlgebra ℝ g₀]
  [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  {P₀ : CartanPair A g₀} [ρP₀ : P₀.pairCoordinates.Presentation] {D : CompactWeightData P₀}
  {Q : ProperThetaStableParabolic P₀ B} [Q.ambientPair.Presentation] {C : BottomLayerCartan D Q} {X : HC.{0} ρP₀.pair}

theorem selected_split_zero (I : ABPTV.BottomLayerInput C X) (h23 : ABPTV.Theorem23Statement P₀)
    (H : ABPTV.InvariantHermitianForm ρP₀ X) (hH : H.Nondegenerate) (R : IntegralDatum)
    (h : R.d = 0 → R.c % 2 = 1 → R.OddSplitFactor
      (Q.leviPairConjugation C.realAdjoint) (I.selectedLevi h23).inducing) :
    R.SplitZero := by
  intro hd hc
  obtain ⟨b, hb⟩ := (I.selectedLevi_hermiticity h23).mp ⟨H, hH⟩
  exact (h hd hc).zero (I.selectedLevi h23).irreducible b hb hd hc

end Selected
end ClassicalFPP.SectionSix
