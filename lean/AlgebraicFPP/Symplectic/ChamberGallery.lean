import AlgebraicFPP.Symplectic.ChamberCrossing
import AlgebraicFPP.Symplectic.GalleryOrder
import ClassicalFPP.SectionFiveQuaternionicKnappSteinInput

/-! A signed gallery with successive end or exchange walls and
all ordered pairs in the regularity relation. -/

noncomputable section
open ClassicalFPP.SectionFour
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 3400
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive.Chamber
variable {s m : ℕ} [NeZero s] {lam : Weight s}
  (F : QuaternionicDeformationParameters s m lam) (t : Set.Ici (0 : ℝ))


def ActiveWall (chamberL chamberR : QuaternionicOrdinaryChamber s)
    (wallP wallQ : Fin s ⊕ Fin s) : Prop :=
    activeDiagonal F wallP < activeDiagonal F wallQ ∧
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
              OrdinaryInduction.splitDiagonalWeights (R := ℝ) (F.exponentsAt t.val) wallP)

def SingleActiveStep (chamberL chamberR : QuaternionicOrdinaryChamber s) : Prop :=
  ∃ wallP wallQ : Fin s ⊕ Fin s, ActiveWall F t chamberL chamberR wallP wallQ

local notation "ζ" => activeDiagonal F
local notation "wt" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

theorem exists_active_gallery (positiveChamber leviOpposite : QuaternionicOrdinaryChamber s)
    (R : QuaternionicOrdinaryChamber s → QuaternionicOrdinaryChamber s → Prop)
    (hKSforward : ∀ a b, (∀ p q : Fin s ⊕ Fin s,
      wt (quaternionicChamberGrading a) p < wt (quaternionicChamberGrading a) q →
      wt (quaternionicChamberGrading b) q < wt (quaternionicChamberGrading b) p →
      wt (F.exponentsAt t.val) p ≤ wt (F.exponentsAt t.val) q) → R a b)
    (hLeviRemainingActive : ∀ (p q : Fin s ⊕ Fin s)
        (hpq : OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (quaternionicChamberGrading leviOpposite) p <
            OrdinaryInduction.splitDiagonalWeights (R := ℝ) (quaternionicChamberGrading leviOpposite) q)
        (hqp : OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (quaternionicChamberGrading (quaternionicOppositeChamber s positiveChamber)) q <
            OrdinaryInduction.splitDiagonalWeights (R := ℝ)
              (quaternionicChamberGrading (quaternionicOppositeChamber s positiveChamber)) p),
        ζ p < ζ q) :
    ∃ (L : ℕ) (γ : Fin (L + 1) → QuaternionicOrdinaryChamber s),
      γ 0 = leviOpposite ∧ γ (Fin.last L) = quaternionicOppositeChamber s positiveChamber ∧
      (∀ i j, i ≤ j → R (γ i) (γ j)) ∧
      ∀ i : Fin L, SingleActiveStep F t (γ i.castSucc) (γ i.succ) := by
  classical
  let galleryStart := quaternionicChamberGrading leviOpposite
  let galleryFinish := quaternionicChamberGrading
    (quaternionicOppositeChamber s positiveChamber)
  obtain ⟨galleryEndpoint, hGalleryEndpointOrder, hGallerySingleWall⟩ :=
    exists_fineSplitFlag_endpoint_with_single_wall galleryStart galleryFinish
      (hChamberGradeSignedInjective leviOpposite)
      (hChamberGradeSignedInjective (quaternionicOppositeChamber s positiveChamber))
  have hGalleryEndpointRegular := signedFlag_injective_of_same_order
    (hChamberGradeSignedInjective (quaternionicOppositeChamber s positiveChamber))
    (fun p q ↦ (hGalleryEndpointOrder p q).symm)
  obtain ⟨galleryLength, galleryTimes, hGalleryTimes⟩ :=
    signedFlagWall_ordered_parameters galleryStart galleryEndpoint
  let galleryRow (u : ℝ) := (1 - u) • galleryStart + u • galleryEndpoint
  obtain ⟨gallerySamples, hGallerySamples, hGalleryFirst, hGalleryLast, hGalleryWalls⟩ :=
    signedFlagWall_chambers galleryStart galleryEndpoint
      (hChamberGradeSignedInjective leviOpposite) hGalleryEndpointRegular galleryTimes hGalleryTimes
  have hRegularSampleNonzero (j : Fin (galleryLength + 1)) (k : Fin s) :
      galleryRow (gallerySamples j) k ≠ 0 := by
    intro hzero
    have h : (Sum.inl k : Fin s ⊕ Fin s) = Sum.inr k := (hGallerySamples j).2
      (by change galleryRow (gallerySamples j) k = -galleryRow (gallerySamples j) k
          rw [hzero, neg_zero])
    cases h
  choose galleryChamber hGalleryChamber using
    (fun i ↦ hRegularFlagChamber (galleryRow (gallerySamples i)) (hGallerySamples i).2)
  have hGalleryChamberFirst (p q : Fin s ⊕ Fin s) :
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (quaternionicChamberGrading (galleryChamber 0)) p <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (quaternionicChamberGrading (galleryChamber 0)) q ↔
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) galleryStart p <
          OrdinaryInduction.splitDiagonalWeights (R := ℝ) galleryStart q :=
    (hGalleryChamber 0 p q).trans (hGalleryFirst p q)
  have hGalleryChamberLast (p q : Fin s ⊕ Fin s) :
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (quaternionicChamberGrading (galleryChamber (Fin.last galleryLength))) p <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (quaternionicChamberGrading (galleryChamber (Fin.last galleryLength))) q ↔
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) galleryFinish p <
          OrdinaryInduction.splitDiagonalWeights (R := ℝ) galleryFinish q :=
    ((hGalleryChamber (Fin.last galleryLength) p q).trans (hGalleryLast p q)).trans
      (hGalleryEndpointOrder p q)
  have hGalleryFirstExact : galleryChamber 0 = leviOpposite :=
    hChamberOrderUnique _ _ hGalleryChamberFirst
  have hGalleryLastExact : galleryChamber (Fin.last galleryLength) =
      quaternionicOppositeChamber s positiveChamber :=
    hChamberOrderUnique _ _ hGalleryChamberLast
  have hGalleryPositionOrder (i : Fin (galleryLength + 1)) (j k : Fin s) :
      (galleryChamber i).1 j < (galleryChamber i).1 k ↔
        |galleryRow (gallerySamples i) j| < |galleryRow (gallerySamples i) k| := by
    have h := hSignedOrderAbs (quaternionicChamberGrading (galleryChamber i))
      (galleryRow (gallerySamples i)) (hChamberGradeNonzero _)
      (hRegularSampleNonzero i) (hGalleryChamber i) j k
    simpa only [hChamberGradeAbs, add_lt_add_iff_right, Nat.cast_lt, Fin.val_fin_lt] using h
  have hGalleryRootRight (i : Fin galleryLength) (p q : Fin s ⊕ Fin s)
      (hpq : OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (galleryRow (gallerySamples i.castSucc)) p <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (galleryRow (gallerySamples i.castSucc)) q)
      (hc : OrdinaryInduction.splitDiagonalWeights (R := ℝ) (galleryRow (galleryTimes i)) p =
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) (galleryRow (galleryTimes i)) q) :
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) (galleryRow (gallerySamples i.succ)) q <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) (galleryRow (gallerySamples i.succ)) p := by
    have ht := ((hGalleryTimes (galleryTimes i)).mp ⟨i, rfl⟩).1
    have hleft := (signedFlagWall_order_on_both_sides galleryStart galleryEndpoint p q
      ht (hGalleryWalls i).1 (hGalleryWalls i).2.1 hc).1.mp hpq
    have hrevtime : 1 - galleryTimes i ∈ Set.Ioo (0 : ℝ) 1 := by
      constructor <;> linarith [ht.1, ht.2]
    have hreverse : OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          ((1 - (1 - galleryTimes i)) • galleryEndpoint +
            (1 - galleryTimes i) • galleryStart) q =
          OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          ((1 - (1 - galleryTimes i)) • galleryEndpoint +
            (1 - galleryTimes i) • galleryStart) p := by
      rw [show 1 - (1 - galleryTimes i) = galleryTimes i by ring, add_comm]
      exact hc.symm
    have hright := signedFlagWall_crossing_oriented galleryEndpoint galleryStart q p
      (1 - galleryTimes i) hrevtime hleft hreverse
    exact (signedFlagWall_order_on_both_sides galleryStart galleryEndpoint q p
      ht (hGalleryWalls i).1 (hGalleryWalls i).2.1 hc.symm).2.mpr hright
  have hGalleryWallActive (i : Fin galleryLength) (p q : Fin s ⊕ Fin s)
      (hpq : OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (galleryRow (gallerySamples i.castSucc)) p <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (galleryRow (gallerySamples i.castSucc)) q)
      (hc : OrdinaryInduction.splitDiagonalWeights (R := ℝ) (galleryRow (galleryTimes i)) p =
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) (galleryRow (galleryTimes i)) q) :
      ζ p < ζ q := by
    have ht := ((hGalleryTimes (galleryTimes i)).mp ⟨i, rfl⟩).1
    have hleft := (signedFlagWall_order_on_both_sides galleryStart galleryEndpoint p q
      ht (hGalleryWalls i).1 (hGalleryWalls i).2.1 hc).1.mp hpq
    have hright := (signedFlagWall_order_on_both_sides galleryStart galleryEndpoint q p
      ht (hGalleryWalls i).1 (hGalleryWalls i).2.1 hc.symm).2.mp
        (hGalleryRootRight i p q hpq hc)
    exact hLeviRemainingActive p q hleft ((hGalleryEndpointOrder q p).mp hright)
  have hGalleryCrossing (i : Fin galleryLength) (p q : Fin s ⊕ Fin s)
      (hpq : OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (galleryRow (gallerySamples i.castSucc)) p <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (galleryRow (gallerySamples i.castSucc)) q)
      (hqp : OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (galleryRow (gallerySamples i.succ)) q <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (galleryRow (gallerySamples i.succ)) p) :
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) (galleryRow (galleryTimes i)) p =
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) (galleryRow (galleryTimes i)) q := by
    rcases lt_trichotomy
        (OrdinaryInduction.splitDiagonalWeights (R := ℝ) (galleryRow (galleryTimes i)) p)
        (OrdinaryInduction.splitDiagonalWeights (R := ℝ) (galleryRow (galleryTimes i)) q) with
      h | h | h
    · exact False.elim (not_lt_of_gt hqp ((hGalleryWalls i).2.2 p q h).2)
    · exact h
    · exact False.elim (not_lt_of_gt hpq ((hGalleryWalls i).2.2 q p h).1)
  have hGalleryRegular (i j : Fin (galleryLength + 1)) (hij : i ≤ j) :
      R (galleryChamber i) (galleryChamber j) := by
    apply hKSforward
    intro p q hpq hqp
    let w (k : Fin (galleryLength + 1)) :=
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) (quaternionicChamberGrading (galleryChamber k))
    obtain ⟨k, _, _, h₁, h₂⟩ := exists_adjacent_loss (fun k ↦ w k p < w k q)
      i j hij hpq (not_lt_of_gt hqp)
    have hne : q ≠ p := fun e ↦ (ne_of_gt hpq) (congrArg (w i) e)
    have hrev : w k.succ q < w k.succ p := lt_of_le_of_ne (le_of_not_gt h₂)
      ((hChamberGradeSignedInjective (galleryChamber k.succ)).ne hne)
    have hleft := (hGalleryChamber k.castSucc p q).mp h₁
    have hright := (hGalleryChamber k.succ q p).mp hrev
    exact hActiveParameter F t p q
      (hGalleryWallActive k p q hleft (hGalleryCrossing k p q hleft hright))
  have hGalleryWallWitness (i : Fin galleryLength) :
      ∃ p q : Fin s ⊕ Fin s,
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
            (galleryRow (gallerySamples i.castSucc)) p <
          OrdinaryInduction.splitDiagonalWeights (R := ℝ)
            (galleryRow (gallerySamples i.castSucc)) q ∧
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) (galleryRow (galleryTimes i)) p =
          OrdinaryInduction.splitDiagonalWeights (R := ℝ) (galleryRow (galleryTimes i)) q ∧
        ζ p < ζ q := by
    obtain ⟨p, q, hpq, hc⟩ := ((hGalleryTimes (galleryTimes i)).mp ⟨i, rfl⟩).2
    have hne : p ≠ q := fun h ↦ hpq (congrArg
      (OrdinaryInduction.splitDiagonalWeights (R := ℝ) galleryStart) h)
    rcases lt_or_gt_of_ne ((hGallerySamples i.castSucc).2.ne hne) with h | h
    · exact ⟨p, q, h, hc, hGalleryWallActive i p q h hc⟩
    · exact ⟨q, p, h, hc.symm, hGalleryWallActive i q p h hc.symm⟩
  refine ⟨galleryLength,galleryChamber,hGalleryFirstExact,hGalleryLastExact,hGalleryRegular,?_⟩
  intro i
  obtain ⟨wallP, wallQ, hWallOrder, hWallCollision, hWallActive⟩ := hGalleryWallWitness i
  have hWallDistinct : wallP ≠ wallQ := fun h ↦ (ne_of_lt hWallOrder)
    (congrArg (OrdinaryInduction.splitDiagonalWeights (R := ℝ)
      (galleryRow (gallerySamples i.castSucc))) h)
  have hWallSupport (p q : Fin s ⊕ Fin s) (hpq : p ≠ q)
      (hc : OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (galleryRow (galleryTimes i)) p =
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (galleryRow (galleryTimes i)) q) :=
    hGallerySingleWall (galleryTimes i) wallP wallQ p q hWallDistinct hpq
      hWallCollision hc
  exact ⟨wallP,wallQ,hWallActive,
    chamber_crossing F t (galleryRow (gallerySamples i.castSucc)) (galleryRow (galleryTimes i))
      (galleryRow (gallerySamples i.succ)) (galleryChamber i.castSucc) (galleryChamber i.succ)
      (hGalleryChamber i.castSucc) (hGalleryChamber i.succ)
      (hGalleryPositionOrder i.castSucc) (hGalleryPositionOrder i.succ)
      (hGalleryWalls i).2.2 wallP wallQ hWallOrder
      (hGalleryRootRight i wallP wallQ hWallOrder hWallCollision) hWallCollision hWallActive hWallSupport⟩

end ClassicalFPP.SectionFive.Chamber
