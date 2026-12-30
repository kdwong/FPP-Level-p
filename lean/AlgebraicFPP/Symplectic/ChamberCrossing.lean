import AlgebraicFPP.Symplectic.ChamberRegularFlags
import AlgebraicFPP.Symplectic.ChamberMovingBounds
import ClassicalFPP.SectionFiveQuaternionicRankOneRestriction
import ClassicalFPP.SectionFourSplitFlagCrossings

/-! The two possible crossings of a single wall in a signed gallery. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Representation UniversalEnvelopingAlgebra
open Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open scoped TensorProduct BigOperators Quaternion DirectSum Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option maxRecDepth 4000
set_option maxHeartbeats 2850000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive.Chamber
attribute [local instance 100] LieRing.ofAssociativeRing

variable {s m : ℕ} [NeZero s] {lam : Weight s}

theorem hChamberExchangeSigns (a : QuaternionicOrdinaryChamber s) (e : Fin 2 ↪ Fin s)
    (j : Fin s) : 0 < quaternionicChamberGrading (quaternionicExchangeChamber s e a) j ↔
      0 < quaternionicChamberGrading a j := by
  rw [hChamberGradePositive, hChamberGradePositive]
  simp only [quaternionicExchangeChamber, Equiv.trans_apply, Equiv.swap_apply_self]

local notation "wt" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "ax" => Sum.elim (id : Fin s → Fin s) (id : Fin s → Fin s)

/-- A simple crossing is an end reflection or an adjacent exchange, with
the parameter difference in the prescribed order. -/
theorem chamber_crossing (F : QuaternionicDeformationParameters s m lam) (t : Set.Ici (0 : ℝ))
    (x z y : Fin s → ℝ) (chamberL chamberR : QuaternionicOrdinaryChamber s)
    (hchL : ∀ p q, wt (quaternionicChamberGrading chamberL) p <
      wt (quaternionicChamberGrading chamberL) q ↔ wt x p < wt x q)
    (hchR : ∀ p q, wt (quaternionicChamberGrading chamberR) p <
      wt (quaternionicChamberGrading chamberR) q ↔ wt y p < wt y q)
    (hposL : ∀ j k, chamberL.1 j < chamberL.1 k ↔ |x j| < |x k|)
    (hposR : ∀ j k, chamberR.1 j < chamberR.1 k ↔ |y j| < |y k|)
    (href : ∀ p q, wt z p < wt z q → wt x p < wt x q ∧ wt y p < wt y q)
    (wallP wallQ : Fin s ⊕ Fin s)
    (hWallOrder : wt x wallP < wt x wallQ)
    (hWallRight : wt y wallQ < wt y wallP)
    (hWallCollision : wt z wallP = wt z wallQ)
    (hWallActive : activeDiagonal F wallP < activeDiagonal F wallQ)
    (hWallSupport : ∀ p q, p ≠ q → wt z p = wt z q →
      ∀ k, (k = ax wallP ∨ k = ax wallQ) ↔ (k = ax p ∨ k = ax q)) :
    let wallU := Sum.elim id id wallP
    let wallV := Sum.elim id id wallQ
    (Sum.elim id id wallP ∈ F.moving ∨
        Sum.elim id id wallQ ∈ F.moving) ∧
    (wallU = wallV →
        chamberL.1 wallU = 0 ∧ wallU ∈ F.moving ∧
          chamberL.2 0 = 1 ∧
          chamberR = quaternionicFirstEndChamber s chamberL) ∧
    (wallU ≠ wallV →
        ∃ e : Fin 2 ↪ Fin s, (e 0).val = (e 1).val + 1 ∧
          chamberR = quaternionicExchangeChamber s e chamberL ∧
          ((chamberL.1.symm (e 0) = wallU ∧
              chamberL.1.symm (e 1) = wallV) ∨
            (chamberL.1.symm (e 0) = wallV ∧
              chamberL.1.symm (e 1) = wallU)) ∧
          quaternionicChamberExponents chamberL (F.exponentsAt t.val) (e 0) -
              quaternionicChamberExponents chamberL (F.exponentsAt t.val) (e 1) =
            OrdinaryInduction.splitDiagonalWeights (R := ℝ) (F.exponentsAt t.val) wallQ -
              OrdinaryInduction.splitDiagonalWeights (R := ℝ) (F.exponentsAt t.val) wallP) := by
  let wallU := Sum.elim id id wallP
  let wallV := Sum.elim id id wallQ
  have hActiveRootCases := Chamber.hActiveRootCases F
  have hGalleryAbsoluteRefinements (j k : Fin s)
      (hjk : |z j| < |z k|) :
      |x j| < |x k| ∧
        |y j| < |y k| :=
    ⟨hAbsoluteRefinement _ _ (fun p q h ↦ (href p q h).1) j k hjk,
      hAbsoluteRefinement _ _ (fun p q h ↦ (href p q h).2) j k hjk⟩
  have hGalleryPositiveRefinement (p : Fin s ⊕ Fin s)
      (hp : 0 < OrdinaryInduction.splitDiagonalWeights (R := ℝ) z p) :
      0 < OrdinaryInduction.splitDiagonalWeights (R := ℝ) x p ∧
        0 < OrdinaryInduction.splitDiagonalWeights (R := ℝ) y p := by
    have hwall : OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          z (oppositeSignedSplitAxis p) <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) z p := by
      rw [hSignedOppositeWeight]
      linarith
    have h := href (oppositeSignedSplitAxis p) p hwall
    simp only [hSignedOppositeWeight] at h
    constructor <;> linarith [h.1, h.2]
  have hGalleryNegativeRefinement (p : Fin s ⊕ Fin s)
      (hp : OrdinaryInduction.splitDiagonalWeights (R := ℝ) z p < 0) :
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) x p < 0 ∧
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) y p < 0 := by
    have hn : 0 < OrdinaryInduction.splitDiagonalWeights (R := ℝ)
        z (oppositeSignedSplitAxis p) := by
      rw [hSignedOppositeWeight]
      linarith
    have hs := hGalleryPositiveRefinement (oppositeSignedSplitAxis p) hn
    simp only [hSignedOppositeWeight] at hs
    constructor <;> linarith [hs.1, hs.2]
  have hGallerySignRefinement (p : Fin s ⊕ Fin s)
      (hp : OrdinaryInduction.splitDiagonalWeights (R := ℝ) z p ≠ 0) :
      (0 < OrdinaryInduction.splitDiagonalWeights (R := ℝ) x p ↔
        0 < OrdinaryInduction.splitDiagonalWeights (R := ℝ) z p) ∧
      (0 < OrdinaryInduction.splitDiagonalWeights (R := ℝ) y p ↔
        0 < OrdinaryInduction.splitDiagonalWeights (R := ℝ) z p) := by
    rcases lt_or_gt_of_ne hp with h | h
    · have hs := hGalleryNegativeRefinement p h
      exact ⟨iff_of_false (not_lt_of_gt hs.1) (not_lt_of_gt h),
        iff_of_false (not_lt_of_gt hs.2) (not_lt_of_gt h)⟩
    · have hs := hGalleryPositiveRefinement p h
      exact ⟨iff_of_true hs.1 h, iff_of_true hs.2 h⟩
  have hWallDistinct : wallP ≠ wallQ := fun h ↦ (ne_of_lt hWallOrder)
    (congrArg (OrdinaryInduction.splitDiagonalWeights (R := ℝ)
      x) h)
  have hWallBlocks := signedFlagWall_absolute_blocks hWallDistinct hWallCollision hWallSupport
  have hWallHasMovingLine : Sum.elim id id wallP ∈ F.moving ∨
      Sum.elim id id wallQ ∈ F.moving := by
    rcases hActiveRootCases wallP wallQ hWallActive with
      ⟨j, k, rfl, rfl, _, hk⟩ | ⟨j, k, rfl, rfl, hj, _⟩ |
        ⟨j, k, rfl, rfl, h⟩
    · exact Or.inr hk
    · exact Or.inl hj
    · exact h
  have hOtherAbsoluteOrder (j k : Fin s)
      (hother : (j ≠ wallU ∧ j ≠ wallV) ∨ (k ≠ wallU ∧ k ≠ wallV)) :
      |x j| < |x k| ↔
        |y j| < |y k| := by
    by_cases hjk : j = k
    · simp only [hjk, lt_self_iff_false]
    have hne : |z j| ≠ |z k| := by
      intro he
      rcases (hWallBlocks.2 j k).mp he with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hjk h
      · rcases hother with h | h
        · exact h.1 rfl
        · exact h.2 rfl
      · rcases hother with h | h
        · exact h.2 rfl
        · exact h.1 rfl
    rcases lt_or_gt_of_ne hne with h | h
    · exact iff_of_true (hGalleryAbsoluteRefinements j k h).1
        (hGalleryAbsoluteRefinements j k h).2
    · exact iff_of_false (not_lt_of_gt (hGalleryAbsoluteRefinements k j h).1)
        (not_lt_of_gt (hGalleryAbsoluteRefinements k j h).2)
  have hOtherPositions (j k : Fin s)
      (hother : (j ≠ wallU ∧ j ≠ wallV) ∨ (k ≠ wallU ∧ k ≠ wallV)) :
      chamberL.1 j < chamberL.1 k ↔
        chamberR.1 j < chamberR.1 k := by
    exact (hposL j k).trans
      ((hOtherAbsoluteOrder j k hother).trans (hposR j k).symm)
  have hWallSignStable (j : Fin s) (hj : z j ≠ 0) :
      (0 < quaternionicChamberGrading chamberL j ↔
        0 < quaternionicChamberGrading chamberR j) := by
    have hs := hGallerySignRefinement (.inl j) hj
    exact (hSignedOrderSign _ _ hchL j).trans
      (hs.1.trans (hs.2.symm.trans (hSignedOrderSign _ _ hchR j).symm))
  have hWallGradeStable (j : Fin s) (hj : z j ≠ 0)
      (hpos : chamberL.1 j = chamberR.1 j) :
      quaternionicChamberGrading chamberL j =
        quaternionicChamberGrading chamberR j := by
    apply hRealAbsSignEq
    · rw [hChamberGradeAbs, hChamberGradeAbs, hpos]
    · exact hWallSignStable j hj
  have hEndChamberIdentity (hEnd : wallU = wallV) :
      chamberL.1 wallU = 0 ∧ wallU ∈ F.moving ∧
        chamberL.2 0 = 1 ∧
        chamberR = quaternionicFirstEndChamber s chamberL := by
    have hpositions : chamberL.1 = chamberR.1 := by
      apply hPermutationOrderUnique
      intro j k
      by_cases hj : j = wallU
      · by_cases hk : k = wallU
        · simp only [hj, hk, lt_self_iff_false]
        · exact hOtherPositions j k (Or.inr ⟨hk, fun h ↦ hk (h.trans hEnd.symm)⟩)
      · exact hOtherPositions j k (Or.inl ⟨hj, fun h ↦ hj (h.trans hEnd.symm)⟩)
    have hzero : z wallU = 0 :=
      (hWallBlocks.1 wallU).mpr ⟨hEnd, rfl⟩
    have hnonzero (j : Fin s) (hj : j ≠ wallU) : z j ≠ 0 :=
      fun h ↦ hj ((hWallBlocks.1 j).mp h).2
    have hfirst : chamberL.1 wallU = 0 := by
      by_contra hu
      let k := chamberL.1.symm (0 : Fin s)
      have hk : chamberL.1 k = 0 :=
        chamberL.1.apply_symm_apply 0
      have hku : k ≠ wallU := fun h ↦ hu
        ((congrArg chamberL.1 h).symm.trans hk)
      have hwall : |z wallU| < |z k| := by
        rw [hzero, abs_zero]
        exact abs_pos.mpr (hnonzero k hku)
      have hleft := (hGalleryAbsoluteRefinements wallU k hwall).1
      have hposition := (hposL wallU k).mpr hleft
      rw [hk] at hposition
      exact (not_lt_of_ge (Fin.zero_le _)) hposition
    have hmove : wallU ∈ F.moving := by
      rcases hWallHasMovingLine with h | h
      · exact h
      · exact hEnd.symm ▸ h
    have hsigned : wallP = Sum.inr wallU ∧ wallQ = Sum.inl wallU := by
      rcases hActiveRootCases wallP wallQ hWallActive with
        ⟨j, k, rfl, rfl, hj, hk⟩ | ⟨j, k, rfl, rfl, hj, hk⟩ |
          ⟨j, k, rfl, rfl, _⟩
      · change j = k at hEnd
        exact False.elim (hj (hEnd.symm ▸ hk))
      · change j = k at hEnd
        exact False.elim (hk (hEnd ▸ hj))
      · change j = k at hEnd
        subst k
        exact ⟨rfl, rfl⟩
    have hsource : 0 < quaternionicChamberGrading chamberL wallU := by
      have ho := (hchL (.inr wallU) (.inl wallU)).mpr
        (by simpa only [hsigned.1, hsigned.2] using hWallOrder)
      change -quaternionicChamberGrading chamberL wallU <
        quaternionicChamberGrading chamberL wallU at ho
      linarith
    have hunit : chamberL.2 0 = 1 := by
      rcases Int.units_eq_one_or (chamberL.2 0) with hu | hu
      · exact hu
      · have h := hsource
        norm_num [quaternionicChamberGrading, hfirst, hu] at h
    have htarget : quaternionicChamberGrading chamberR wallU < 0 := by
      have ho := (hchR (.inl wallU) (.inr wallU)).mpr
        (by simpa only [hsigned.1, hsigned.2] using hWallRight)
      change quaternionicChamberGrading chamberR wallU <
        -quaternionicChamberGrading chamberR wallU at ho
      linarith
    have hflip : quaternionicChamberGrading chamberR wallU =
        -quaternionicChamberGrading chamberL wallU := by
      have h : |quaternionicChamberGrading chamberR wallU| =
          |quaternionicChamberGrading chamberL wallU| := by
        rw [hChamberGradeAbs, hChamberGradeAbs, hpositions]
      rw [abs_of_neg htarget, abs_of_pos hsource] at h
      linarith
    have hend (j : Fin s) :
        quaternionicChamberGrading (quaternionicFirstEndChamber s chamberL) j =
          if (chamberL.1 j).val = 0 then
            -quaternionicChamberGrading chamberL j
          else quaternionicChamberGrading chamberL j := by
      simp only [quaternionicFirstEndChamber, quaternionicChamberGrading]
      split_ifs <;> simp only [Units.val_neg, Int.cast_neg, neg_mul]
    have hgrades (j : Fin s) : quaternionicChamberGrading chamberR j =
        quaternionicChamberGrading (quaternionicFirstEndChamber s chamberL) j := by
      rw [hend]
      by_cases hj : j = wallU
      · subst j
        rw [hfirst]
        exact hflip
      · have hp : (chamberL.1 j).val ≠ 0 := by
          intro h
          apply hj
          exact chamberL.1.injective ((Fin.ext h).trans hfirst.symm)
        rw [if_neg hp]
        exact (hWallGradeStable j (hnonzero j hj)
          (congrArg (fun π : Equiv.Perm (Fin s) ↦ π j) hpositions)).symm
    refine ⟨hfirst, hmove, hunit, hChamberOrderUnique _ _ ?_⟩
    intro p q
    rw [funext hgrades]
  have hExchangeChamberIdentity (hExchange : wallU ≠ wallV) :
      ∃ e : Fin 2 ↪ Fin s, (e 0).val = (e 1).val + 1 ∧
        chamberR = quaternionicExchangeChamber s e chamberL ∧
        ((chamberL.1.symm (e 0) = wallU ∧
            chamberL.1.symm (e 1) = wallV) ∨
          (chamberL.1.symm (e 0) = wallV ∧
            chamberL.1.symm (e 1) = wallU)) ∧
        quaternionicChamberExponents chamberL (F.exponentsAt t.val) (e 0) -
            quaternionicChamberExponents chamberL (F.exponentsAt t.val) (e 1) =
          OrdinaryInduction.splitDiagonalWeights (R := ℝ) (F.exponentsAt t.val) wallQ -
            OrdinaryInduction.splitDiagonalWeights (R := ℝ) (F.exponentsAt t.val) wallP := by
    have hnonzero (j : Fin s) : z j ≠ 0 :=
      fun h ↦ hExchange ((hWallBlocks.1 j).mp h).1
    have hp : OrdinaryInduction.splitDiagonalWeights (R := ℝ)
        z wallP ≠ 0 := by
      intro h
      have he : |z wallU| = 0 :=
        (hSignedAbsoluteWeight z wallP).symm.trans
          (by rw [h, abs_zero])
      exact hnonzero wallU (abs_eq_zero.mp he)
    have hpair : ∃ u v : Fin s, ((u = wallU ∧ v = wallV) ∨ (u = wallV ∧ v = wallU)) ∧
        chamberL.1 u < chamberL.1 v ∧
        chamberR.1 v < chamberR.1 u ∧
        quaternionicChamberExponents chamberL (F.exponentsAt t.val)
              (chamberL.1 v) -
            quaternionicChamberExponents chamberL (F.exponentsAt t.val)
              (chamberL.1 u) =
          OrdinaryInduction.splitDiagonalWeights (R := ℝ) (F.exponentsAt t.val) wallQ -
            OrdinaryInduction.splitDiagonalWeights (R := ℝ) (F.exponentsAt t.val) wallP := by
      rcases lt_or_gt_of_ne hp with hneg | hpos
      · have hnegQ : OrdinaryInduction.splitDiagonalWeights (R := ℝ)
            z wallQ < 0 := hWallCollision ▸ hneg
        have hP := hGalleryNegativeRefinement wallP hneg
        have hQ := hGalleryNegativeRefinement wallQ hnegQ
        have hleft : |x wallV| <
            |x wallU| := by
          rw [← hSignedAbsoluteWeight x wallQ,
            ← hSignedAbsoluteWeight x wallP,
            abs_of_neg hQ.1, abs_of_neg hP.1]
          exact neg_lt_neg hWallOrder
        have hright : |y wallU| <
            |y wallV| := by
          rw [← hSignedAbsoluteWeight y wallP,
            ← hSignedAbsoluteWeight y wallQ,
            abs_of_neg hP.2, abs_of_neg hQ.2]
          exact neg_lt_neg hWallRight
        have hPopp : 0 < OrdinaryInduction.splitDiagonalWeights (R := ℝ)
            x (oppositeSignedSplitAxis wallP) := by
          rw [hSignedOppositeWeight]
          exact neg_pos.mpr hP.1
        have hQopp : 0 < OrdinaryInduction.splitDiagonalWeights (R := ℝ)
            x (oppositeSignedSplitAxis wallQ) := by
          rw [hSignedOppositeWeight]
          exact neg_pos.mpr hQ.1
        have hparamP := hChamberPositiveAxisParameter chamberL
          (F.exponentsAt t.val) (oppositeSignedSplitAxis wallP)
          ((hSignedOrderPositiveAxis _ _ hchL _).mpr hPopp)
        have hparamQ := hChamberPositiveAxisParameter chamberL
          (F.exponentsAt t.val) (oppositeSignedSplitAxis wallQ)
          ((hSignedOrderPositiveAxis _ _ hchL _).mpr hQopp)
        simp only [hSignedOppositeAxis, hSignedOppositeWeight] at hparamP hparamQ
        refine ⟨wallV, wallU, Or.inr ⟨rfl, rfl⟩,
          (hposL wallV wallU).mpr hleft,
          (hposR wallU wallV).mpr hright, ?_⟩
        rw [hparamP, hparamQ]
        ring
      · have hposQ : 0 < OrdinaryInduction.splitDiagonalWeights (R := ℝ)
            z wallQ := hWallCollision ▸ hpos
        have hP := hGalleryPositiveRefinement wallP hpos
        have hQ := hGalleryPositiveRefinement wallQ hposQ
        have hleft : |x wallU| <
            |x wallV| := by
          rw [← hSignedAbsoluteWeight x wallP,
            ← hSignedAbsoluteWeight x wallQ,
            abs_of_pos hP.1, abs_of_pos hQ.1]
          exact hWallOrder
        have hright : |y wallV| <
            |y wallU| := by
          rw [← hSignedAbsoluteWeight y wallQ,
            ← hSignedAbsoluteWeight y wallP,
            abs_of_pos hQ.2, abs_of_pos hP.2]
          exact hWallRight
        have hparamP := hChamberPositiveAxisParameter chamberL
          (F.exponentsAt t.val) wallP
          ((hSignedOrderPositiveAxis _ _ hchL wallP).mpr hP.1)
        have hparamQ := hChamberPositiveAxisParameter chamberL
          (F.exponentsAt t.val) wallQ
          ((hSignedOrderPositiveAxis _ _ hchL wallQ).mpr hQ.1)
        refine ⟨wallU, wallV, Or.inl ⟨rfl, rfl⟩,
          (hposL wallU wallV).mpr hleft,
          (hposR wallV wallU).mpr hright, ?_⟩
        rw [hparamQ, hparamP]
    obtain ⟨u, v, hsupport, huv, hvu, hparameter⟩ := hpair
    have hother (j k : Fin s) (h : (j ≠ u ∧ j ≠ v) ∨ (k ≠ u ∧ k ≠ v)) :
        chamberL.1 j < chamberL.1 k ↔
          chamberR.1 j < chamberR.1 k := by
      apply hOtherPositions j k
      rcases hsupport with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h
      · rcases h with ⟨hjv, hju⟩ | ⟨hkv, hku⟩
        · exact Or.inl ⟨hju, hjv⟩
        · exact Or.inr ⟨hku, hkv⟩
    obtain ⟨hadj, hpositions⟩ := hPermutationSingleSwap
      chamberL.1 chamberR.1 u v huv hvu hother
    have hne : chamberL.1 v ≠ chamberL.1 u := ne_of_gt huv
    let e : Fin 2 ↪ Fin s := ⟨![chamberL.1 v, chamberL.1 u], by
      intro j k h
      fin_cases j <;> fin_cases k
      · rfl
      · exact False.elim (hne h)
      · exact False.elim (hne h.symm)
      · rfl⟩
    have hcandidate : chamberR.1 =
        (quaternionicExchangeChamber s e chamberL).1 := by
      change chamberR.1 = chamberL.1.trans
        (Equiv.swap (chamberL.1 v) (chamberL.1 u))
      rw [Equiv.swap_comm]
      exact hpositions
    have hgrades (j : Fin s) : quaternionicChamberGrading chamberR j =
        quaternionicChamberGrading (quaternionicExchangeChamber s e chamberL) j := by
      apply hRealAbsSignEq
      · rw [hChamberGradeAbs, hChamberGradeAbs, hcandidate]
      · exact (hWallSignStable j (hnonzero j)).symm.trans
          (hChamberExchangeSigns chamberL e j).symm
    have he : chamberR = quaternionicExchangeChamber s e chamberL := by
      apply hChamberOrderUnique
      intro p q
      rw [funext hgrades]
    have hinv₀ : chamberL.1.symm (e 0) = v :=
      chamberL.1.symm_apply_apply v
    have hinv₁ : chamberL.1.symm (e 1) = u :=
      chamberL.1.symm_apply_apply u
    refine ⟨e, hadj, he, ?_, hparameter⟩
    rcases hsupport with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inr ⟨hinv₀.trans hv, hinv₁.trans hu⟩
    · exact Or.inl ⟨hinv₀.trans hv, hinv₁.trans hu⟩
  exact ⟨hWallHasMovingLine, hEndChamberIdentity, hExchangeChamberIdentity⟩

end ClassicalFPP.SectionFive.Chamber
