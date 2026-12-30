import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.ExchangeTensorSection
import AlgebraicFPP.Symplectic.ExchangeCoefficientSupport
import AlgebraicFPP.Symplectic.ChamberWallKernel
import AlgebraicFPP.Symplectic.ChamberGallery
import AlgebraicFPP.Symplectic.ChamberDetectingFactors
import AlgebraicFPP.Symplectic.ChamberFrobeniusHighest
import AlgebraicFPP.Symplectic.ChamberExchangeUnique
import AlgebraicFPP.Symplectic.ChamberExchangeAction
import AlgebraicFPP.Symplectic.ChamberExchangeFrame
import AlgebraicFPP.Symplectic.ChamberExchangeRange
import AlgebraicFPP.Symplectic.ChamberTensorCartan
import AlgebraicFPP.Symplectic.ChamberExchangeCriterion
import AlgebraicFPP.Symplectic.ChamberExchangeTransition
import AlgebraicFPP.Symplectic.ChamberLowestKernel
import AlgebraicFPP.Symplectic.ChamberProjectedTensor
import ClassicalFPP.SectionFiveQuaternionicLowestComparison
import ClassicalFPP.SectionFiveQuaternionicSelectedDeformation

/-! The nonzero transition scalar for the two positions exchanged at a wall. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Representation UniversalEnvelopingAlgebra
open Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open AlgebraicGeometry Scheme Langlands.AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj BigOperators Quaternion DirectSum

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
open Chamber

attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

set_option allowUnsafeReducibility true in
attribute [local reducible] quaternionicChamberDegrees

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

local notation "Ray" => Set.Ici (0 : ℝ)
local notation "R[" r "]" => quaternionicCompactCoordinateAlgebra r
local notation "K[" r "]" => points ℝ (Spec (CommRingCat.of R[r])) ℝ

set_option maxHeartbeats 750000 in
theorem Chamber.exchange_pair_scalar {s m : ℕ} [NeZero s] {lam : Weight s}
    (F : QuaternionicDeformationParameters s m lam)
    (σ : Fin s ⊕ Fin s)
    (hDetectingShiftCases : (minusculeShiftDegree σ = -1 ∧ ∃ i ∈ F.moving, lam i = 1) ∨
      (minusculeShiftDegree σ = 1 ∧ ∀ i ∈ F.moving, lam i = 0))
    (t : Ray) (a₁ a₂ : QuaternionicOrdinaryChamber s)
    (wallP wallQ : Fin s ⊕ Fin s) (hwall : ActiveWall F t a₁ a₂ wallP wallQ)
    (hIsEnd : Sum.elim id id wallP ≠ Sum.elim id id wallQ) :
    ∃ e f : Fin 2 ↪ Fin s, (e 0).val = (e 1).val + 1 ∧
      a₂ = quaternionicExchangeChamber s e a₁ ∧ f 0 ∈ F.moving ∧
      (∃ π : Equiv.Perm (Fin 2), ((π.toEmbedding.trans e).trans a₁.1.symm.toEmbedding) = f) ∧
      ∀ (θ : Weight 2) (hdom : θ 1 ≤ θ 0)
        (hrows : (lam (f 0) = 0 ∧ ((θ 0 = lam (f 1) ∧ θ 1 = 0) ∨ (θ 0 = lam (f 1) + 1 ∧ θ 1 = 1))) ∨
          (lam (f 0) = 1 ∧ ((θ 0 = lam (f 1) ∧ θ 1 = 1) ∨ (θ 0 = lam (f 1) + 1 ∧ θ 1 = 0))))
        (hminus : lam (f 0) = 0 → minusculeShiftDegree σ = -1 → θ 0 = lam (f 1) ∧ θ 1 = 0),
        ¬(θ 0 = max (lam (f 0)) (lam (f 1)) ∧ θ 1 = min (lam (f 0)) (lam (f 1))) →
        let x := quaternionicChamberExponents a₁ (F.exponentsAt t.val)
        let «μ» := quaternionicChamberDegrees a₁ lam
        (x (e 0) : ℂ) - (x (e 1) : ℂ) +
          (((exchangeCasimir (max («μ» (e 0)) («μ» (e 1)) : ℕ) (min («μ» (e 0)) («μ» (e 1)) : ℕ) : ℝ) : ℂ) -
            (exchangeCasimir (θ 0 : ℝ) (θ 1 : ℝ) : ℝ)) / 2 ≠ 0 := by
  classical
  let exchangeThreshold (k l : ℕ) (θ : Weight 2) : ℝ :=
    (exchangeCasimir (θ 0 : ℝ) (θ 1 : ℝ) -
      exchangeCasimir (max k l : ℕ) (min k l : ℕ)) / 2
  have hFixedExchangeBounds := @Chamber.hFixedExchangeBounds s m lam F t
  have hMovingExchangeRegular := @Chamber.hMovingExchangeRegular s m lam F σ t hDetectingShiftCases
  have hActiveRootCases := Chamber.hActiveRootCases F
  have hWallActive := hwall.1
  let wallU := Sum.elim id id wallP
  let wallV := Sum.elim id id wallQ
  have hWallHasMovingLine := hwall.2.1
  have hExchangeChamberIdentity := hwall.2.2.2
  have hMovingOriginalPair (e : Fin 2 ↪ Fin s)
      (hsupport : ((a₁.1.symm (e 0) = wallU ∧
          a₁.1.symm (e 1) = wallV) ∨
        (a₁.1.symm (e 0) = wallV ∧
          a₁.1.symm (e 1) = wallU))) :
      ∃ f : Fin 2 ↪ Fin s,
        (f = e.trans a₁.1.symm.toEmbedding ∨
          f = (Equiv.swap (0 : Fin 2) 1).toEmbedding.trans
            (e.trans a₁.1.symm.toEmbedding)) ∧
        f 0 ∈ F.moving ∧ ((f 0 = wallU ∧ f 1 = wallV) ∨ (f 0 = wallV ∧ f 1 = wallU)) := by
    let original := e.trans a₁.1.symm.toEmbedding
    have hs : (original 0 = wallU ∧ original 1 = wallV) ∨
        (original 0 = wallV ∧ original 1 = wallU) := hsupport
    have hm : original 0 ∈ F.moving ∨ original 1 ∈ F.moving := by
      rcases hs with h | h
      · simpa only [h.1, h.2] using hWallHasMovingLine
      · simpa only [h.1, h.2] using hWallHasMovingLine.elim Or.inr Or.inl
    by_cases hfirst : original 0 ∈ F.moving
    · exact ⟨original, Or.inl rfl, hfirst, hs⟩
    · refine ⟨(Equiv.swap (0 : Fin 2) 1).toEmbedding.trans original, Or.inr rfl,
        hm.resolve_left hfirst, ?_⟩
      change (original 1 = wallU ∧ original 0 = wallV) ∨
        (original 1 = wallV ∧ original 0 = wallU)
      rcases hs with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
      · exact Or.inr ⟨h₁, h₀⟩
      · exact Or.inl ⟨h₁, h₀⟩
  let exchangeOrderedPair (hExchange : wallU ≠ wallV) : Fin 2 ↪ Fin s :=
    (hExchangeChamberIdentity hExchange).choose
  let exchangeSmallPair (hExchange : wallU ≠ wallV) : Fin 2 ↪ Fin s :=
    (hMovingOriginalPair (exchangeOrderedPair hExchange)
      (hExchangeChamberIdentity hExchange).choose_spec.2.2.1).choose
  have hExchangeSmallMoving (hExchange : wallU ≠ wallV) : exchangeSmallPair hExchange 0 ∈ F.moving :=
    (hMovingOriginalPair (exchangeOrderedPair hExchange)
      (hExchangeChamberIdentity hExchange).choose_spec.2.2.1).choose_spec.2.1
  have hExchangeSmallSupport (hExchange : wallU ≠ wallV) :
      (exchangeSmallPair hExchange 0 = wallU ∧ exchangeSmallPair hExchange 1 = wallV) ∨
        (exchangeSmallPair hExchange 0 = wallV ∧ exchangeSmallPair hExchange 1 = wallU) :=
    (hMovingOriginalPair (exchangeOrderedPair hExchange)
      (hExchangeChamberIdentity hExchange).choose_spec.2.2.1).choose_spec.2.2
  let wallParameter := OrdinaryInduction.splitDiagonalWeights (R := ℝ) (F.exponentsAt t.val) wallQ -
    OrdinaryInduction.splitDiagonalWeights (R := ℝ) (F.exponentsAt t.val) wallP
  have hWallDetectedScalar (j k : Fin s) (hj : j ∈ F.moving)
      (hsupport : (j = wallU ∧ k = wallV) ∨ (j = wallV ∧ k = wallU))
      (θ : Weight 2) (hdom : θ 1 ≤ θ 0)
      (hrows : (lam j = 0 ∧ ((θ 0 = lam k ∧ θ 1 = 0) ∨ (θ 0 = lam k + 1 ∧ θ 1 = 1))) ∨
        (lam j = 1 ∧ ((θ 0 = lam k ∧ θ 1 = 1) ∨ (θ 0 = lam k + 1 ∧ θ 1 = 0))))
      (hminus : lam j = 0 → minusculeShiftDegree σ = -1 → θ 0 = lam k ∧ θ 1 = 0) :
      (θ 0 = max (lam j) (lam k) ∧ θ 1 = min (lam j) (lam k)) ∨
        (((exchangeThreshold (lam j) (lam k) θ : ℝ) : ℂ) - wallParameter) /
          (exchangeThreshold (lam j) (lam k) θ + wallParameter) ≠ 0 := by
    have hparameter :
        (k ∉ F.moving ∧ wallParameter = F.exponentsAt t.val j - F.exponentsAt t.val k) ∨
          wallParameter = F.exponentsAt t.val j + F.exponentsAt t.val k := by
      rcases hActiveRootCases wallP wallQ hWallActive with
        ⟨a, b, hp, hq, ha, _⟩ | ⟨a, b, hp, hq, _, hb⟩ | ⟨a, b, hp, hq, _⟩
      · simp only [id_eq, wallU, wallV, hp, hq, Sum.elim_inl] at hsupport
        rcases hsupport with ⟨hj', _⟩ | ⟨hj', hk'⟩
        · exact (ha (hj' ▸ hj)).elim
        · left
          rw [hj', hk']
          exact ⟨ha, by simp only [Algebra.algebraMap_self_apply, wallParameter, hp, hq, OrdinaryInduction.splitDiagonalWeights, Sum.elim_inl]⟩
      · simp only [id_eq, wallU, wallV, hp, hq, Sum.elim_inr] at hsupport
        rcases hsupport with ⟨hj', hk'⟩ | ⟨hj', _⟩
        · left
          rw [hj', hk']
          exact ⟨hb, by simp only [Algebra.algebraMap_self_apply, wallParameter, hp, hq, OrdinaryInduction.splitDiagonalWeights,
            Sum.elim_inr, neg_sub_neg]⟩
        · exact (hb (hj' ▸ hj)).elim
      · right
        simp only [id_eq, wallU, wallV, hp, hq, Sum.elim_inl, Sum.elim_inr] at hsupport
        rcases hsupport with ⟨hj', hk'⟩ | ⟨hj', hk'⟩ <;>
          simp only [Algebra.algebraMap_self_apply, wallParameter, hp, hq, hj', hk', OrdinaryInduction.splitDiagonalWeights,
            Sum.elim_inl, Sum.elim_inr, sub_neg_eq_add, add_comm]
    rcases hparameter with ⟨hk, he⟩ | he
    · rw [he]
      exact hExchangeAdditional (lam j) (lam k) θ hdom hrows _ (hFixedExchangeBounds hj hk).1
    · rw [he]
      by_cases hk : k ∈ F.moving
      · simpa only [Complex.ofReal_add] using hMovingExchangeRegular hj hk θ hdom hrows hminus
      · exact hExchangeAdditional (lam j) (lam k) θ hdom hrows _ (hFixedExchangeBounds hj hk).2
  have hExchangeActualTransitionScalar (hExchange : wallU ≠ wallV) (θ : Weight 2)
      (hθ : (((exchangeThreshold (lam (exchangeSmallPair hExchange 0))
        (lam (exchangeSmallPair hExchange 1)) θ : ℝ) : ℂ) - wallParameter) /
        (exchangeThreshold (lam (exchangeSmallPair hExchange 0))
          (lam (exchangeSmallPair hExchange 1)) θ + wallParameter) ≠ 0) :
      let a := a₁
      let e := exchangeOrderedPair hExchange
      let x := quaternionicChamberExponents a (F.exponentsAt t.val)
      let «μ» := quaternionicChamberDegrees a lam
      (x (e 0) : ℂ) - (x (e 1) : ℂ) +
        (((exchangeCasimir (max («μ» (e 0)) («μ» (e 1)) : ℕ) (min («μ» (e 0)) («μ» (e 1)) : ℕ) : ℝ) : ℂ) -
          (exchangeCasimir (θ 0 : ℝ) (θ 1 : ℝ) : ℝ)) / 2 ≠ 0 := by
    intro a e x «μ»
    let f := exchangeSmallPair hExchange
    let original := e.trans a.1.symm.toEmbedding
    have hperm : f = original ∨ f =
        (Equiv.swap (0 : Fin 2) 1).toEmbedding.trans original :=
      (hMovingOriginalPair (exchangeOrderedPair hExchange)
        (hExchangeChamberIdentity hExchange).choose_spec.2.2.1).choose_spec.1
    have hμ (j : Fin 2) : «μ» (e j) = lam (original j) := rfl
    have hmax : max («μ» (e 0)) («μ» (e 1)) = max (lam (f 0)) (lam (f 1)) := by
      rw [hμ, hμ]
      rcases hperm with h | h
      · rw [h]
      · simpa only [h, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
          Equiv.swap_apply_left, Equiv.swap_apply_right] using
            max_comm (lam (original 0)) (lam (original 1))
    have hmin : min («μ» (e 0)) («μ» (e 1)) = min (lam (f 0)) (lam (f 1)) := by
      rw [hμ, hμ]
      rcases hperm with h | h
      · rw [h]
      · simpa only [h, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
          Equiv.swap_apply_left, Equiv.swap_apply_right] using
            min_comm (lam (original 0)) (lam (original 1))
    have hx : x (e 0) - x (e 1) = wallParameter :=
      (hExchangeChamberIdentity hExchange).choose_spec.2.2.2
    change ((exchangeThreshold (lam (f 0)) (lam (f 1)) θ : ℂ) - wallParameter) /
      ((exchangeThreshold (lam (f 0)) (lam (f 1)) θ : ℂ) + wallParameter) ≠ 0 at hθ
    intro h
    apply hθ
    have hnum : (exchangeThreshold (lam (f 0)) (lam (f 1)) θ : ℂ) - wallParameter = 0 := by
      dsimp only [exchangeThreshold]
      rw [← hmax, ← hmin]
      exact hThresholdDifference (x (e 0)) (x (e 1)) _ _ wallParameter hx h
    rw [hnum, zero_div]
  have hEnd := hIsEnd
  let a := a₁
  let e := exchangeOrderedPair hEnd
  let f := exchangeSmallPair hEnd
  let b := e.trans a.1.symm.toEmbedding
  have hs₁ := hExchangeSmallMoving hEnd
  have hs₂ := hExchangeSmallSupport hEnd
  refine ⟨e, f, (hExchangeChamberIdentity hEnd).choose_spec.1,
    (hExchangeChamberIdentity hEnd).choose_spec.2.1, hs₁, ?_, ?_⟩
  · have hperm : f = b ∨ f = (Equiv.swap (0 : Fin 2) 1).toEmbedding.trans b :=
      (hMovingOriginalPair (exchangeOrderedPair hEnd)
        (hExchangeChamberIdentity hEnd).choose_spec.2.2.1).choose_spec.1
    rcases hperm with h | h
    · refine ⟨Equiv.refl (Fin 2), ?_⟩
      rw [h]
      ext j
      rfl
    · refine ⟨Equiv.swap (0 : Fin 2) 1, ?_⟩
      rw [h]
      ext j
      rfl
  intro θ hDom hRows hMinus hNot
  exact hExchangeActualTransitionScalar hEnd θ
    ((hWallDetectedScalar (f 0) (f 1) hs₁ hs₂ θ hDom hRows hMinus).resolve_left hNot)

end ClassicalFPP.SectionFive
