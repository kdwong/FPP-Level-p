import ClassicalFPP.SectionFourTrivialDescendingWallSequence
import ClassicalFPP.SectionFourTrivialCoarsenedLevi
import ClassicalFPP.SectionFourLemma47ProductBlockWeights

noncomputable section

set_option quotPrecheck false

set_option autoImplicit false

namespace ClassicalFPP.SectionFour

namespace WallGradeLabel

/-- The underlying block of a signed axis. The zero label denotes
the original symplectic block. -/
def underlyingBlock {J : Type*} : WallGradeLabel J → Option J
  | .zero => none
  | .positive p | .negative p => some p

theorem abs_gradeForm {J : Type*} (a : WallGradeLabel J) (d : J → ℝ)
    (hd : ∀ p, 0 < d p) :
    |a.gradeForm d| = (a.underlyingBlock).elim 0 d := by
  cases a <;> simp [gradeForm, underlyingBlock, abs_of_pos, hd]

theorem underlyingBlock_eq_of_gradeForm_eq {J : Type*}
    {a b : WallGradeLabel J} {d : J → ℝ}
    (hd : ∀ p, 0 < d p) (hi : Function.Injective d) (h : a.gradeForm d = b.gradeForm d) :
    a.underlyingBlock = b.underlyingBlock := by
  have he := congrArg abs h
  rw [abs_gradeForm a d hd, abs_gradeForm b d hd] at he
  cases a <;> cases b <;>
    simp only [underlyingBlock, Option.elim_none, Option.elim_some, Option.some.injEq] at he ⊢ <;>
    first
    | rfl
    | exact hi he
    | exact (ne_of_gt (hd _) he).elim
    | exact (ne_of_gt (hd _) he.symm).elim

end WallGradeLabel

namespace ComplementaryRootSignature

variable {J : Type} [DecidableEq J]

/-- The block identification at an exchange, extended by the identity
on the original zero label. -/
abbrev exchangeBlockMap (p q : J) (hpq : p ≠ q) :
    Option J → Option {i : J // i ≠ q} :=
  fun i ↦ i.bind (splitExchangeWallLabels p q hpq)

/-- The block identification at the end wall. -/
abbrev endBlockMap (p : J) : Option J → Option {i : J // i ≠ p} :=
  fun i ↦ i.bind (splitEndWallLabels p)

theorem endBlockMap_eq_of_crosses {p : J} {a b : WallGradeLabel J}
    (h : (ComplementaryRootSignature.end p).Crosses a b) :
    endBlockMap p a.underlyingBlock = endBlockMap p b.underlyingBlock := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [endBlockMap, WallGradeLabel.underlyingBlock, splitEndWallLabels]

theorem exchangeBlockMap_same_active (p q : J) (hpq : p ≠ q) :
    exchangeBlockMap p q hpq (some p) = exchangeBlockMap p q hpq (some q) := by
  exact ((splitExchangeWallLabels_eq_active p q hpq p).2 (.inl rfl)).trans
    ((splitExchangeWallLabels_eq_active p q hpq q).2 (.inr rfl)).symm

theorem exchangeBlockMap_off_active (p q : J) (hpq : p ≠ q)
    {u v : Option J} (hu : exchangeBlockMap p q hpq u ≠ some ⟨p,hpq⟩)
    (h : exchangeBlockMap p q hpq u = exchangeBlockMap p q hpq v) :
    u = v := by
  have hv : exchangeBlockMap p q hpq v ≠ some ⟨p,hpq⟩ := fun he ↦ hu (h.trans he)
  rcases u with _ | u <;> rcases v with _ | v
  · rfl
  · exact (splitExchangeWallLabels_ne_none p q hpq v h.symm).elim
  · exact (splitExchangeWallLabels_ne_none p q hpq u h).elim
  · have huq : u ≠ q := fun he ↦ hu ((splitExchangeWallLabels_eq_active p q hpq u).2 (.inr he))
    have hvq : v ≠ q := fun he ↦ hv ((splitExchangeWallLabels_eq_active p q hpq v).2 (.inr he))
    change splitExchangeWallLabels p q hpq u = splitExchangeWallLabels p q hpq v at h
    simp only [splitExchangeWallLabels, dif_neg huq, dif_neg hvq, Option.some.injEq] at h
    exact congrArg some (congrArg Subtype.val h)

theorem endBlockMap_off_active (p : J) {u v : Option J}
    (hu : endBlockMap p u ≠ none) (h : endBlockMap p u = endBlockMap p v) :
    u = v := by
  have hv : endBlockMap p v ≠ none := fun he ↦ hu (h.trans he)
  rcases u with _ | u
  · exact (hu rfl).elim
  rcases v with _ | v
  · exact (hv rfl).elim
  have hup : u ≠ p := fun he ↦ hu ((splitEndWallLabels_eq_none p u).2 he)
  have hvp : v ≠ p := fun he ↦ hv ((splitEndWallLabels_eq_none p v).2 he)
  change splitEndWallLabels p u = splitEndWallLabels p v at h
  simp only [splitEndWallLabels, dif_neg hup, dif_neg hvp, Option.some.injEq] at h
  exact congrArg some (congrArg Subtype.val h)

theorem exchangeBlockMap_eq_of_difference_crosses {p q : J} (hpq : p ≠ q)
    {a b : WallGradeLabel J} (h : (ComplementaryRootSignature.difference p q).Crosses a b) :
    exchangeBlockMap p q hpq a.underlyingBlock = exchangeBlockMap p q hpq b.underlyingBlock := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact exchangeBlockMap_same_active p q hpq
  · exact (exchangeBlockMap_same_active p q hpq).symm

theorem exchangeBlockMap_eq_of_sumFixed_crosses {p q : J} (hpq : p ≠ q)
    {a b : WallGradeLabel J} (h : (ComplementaryRootSignature.sumFixed p q).Crosses a b) :
    exchangeBlockMap p q hpq a.underlyingBlock = exchangeBlockMap p q hpq b.underlyingBlock := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact exchangeBlockMap_same_active p q hpq
  · exact (exchangeBlockMap_same_active p q hpq).symm

theorem exchangeBlockMap_eq_of_sumMoving_crosses {p q : J} (hpq : p ≠ q)
    {a b : WallGradeLabel J} (h : (ComplementaryRootSignature.sumMoving p q).Crosses a b) :
    exchangeBlockMap p q hpq a.underlyingBlock = exchangeBlockMap p q hpq b.underlyingBlock :=
  exchangeBlockMap_eq_of_sumFixed_crosses hpq h

end ComplementaryRootSignature

section Prescribed

variable {n m R j b : ℕ}
local notation "J" => Lemma47SplitBlock R j b
local notation "D" => Fin (n + 1) ⊕ Fin (n + 1)
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin (n + 1))
    (d : Lemma47SplitBlock R j b → ℝ) (S : Finset (Fin b))

@[simp] theorem prescribedWallLabel_underlying_inl (i : Fin (n + 1)) :
    (prescribedWallLabel e (.inl i)).underlyingBlock = (lemma47ProductBlockLabel (n := n) e) i := by
  obtain ⟨i,rfl⟩ := e.surjective i
  rcases i with i | i <;> simp [prescribedWallLabel, WallGradeLabel.underlyingBlock,
    lemma47ProductBlockLabel]

@[simp] theorem prescribedWallLabel_underlying_inr (i : Fin (n + 1)) :
    (prescribedWallLabel e (.inr i)).underlyingBlock = (lemma47ProductBlockLabel (n := n) e) i := by
  obtain ⟨i,rfl⟩ := e.surjective i
  rcases i with i | i <;> simp [prescribedWallLabel, WallGradeLabel.underlyingBlock,
    lemma47ProductBlockLabel]

variable (hd : ∀ p, 0 < d p) (hi : Function.Injective d)
    (s : ComplementaryWallSequence
      (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) (S.map (plateauTrivialLineAxis e)))
    (href : ∀ u v : Fin (n + 1) ⊕ Fin (n + 1),
      w (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) u <
        w (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) v →
      w (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) u <
        w (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) v)
    (i : Fin (complementaryWallTimes
      (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d)
      (S.map (plateauTrivialLineAxis e))).card)

include hd hi href in
/-- A signed grade equality at the wall is either an equality of
original blocks or one of the specified strict comparisons that is
lost at that wall. -/
theorem prescribedWall_abs_eq_blockMap
    {Q : Type} (label : Option J → Q) (r : ComplementaryRootSignature J)
    (hcross : ∀ u v : D, (w (s.descendingFlag i.castSucc) u < w (s.descendingFlag i.castSucc) v ∧ w (s.descendingWall i) u = w (s.descendingWall i) v) ↔ r.Crosses (prescribedWallLabel e u) (prescribedWallLabel e v))
    (hlabel : ∀ u v : WallGradeLabel J, r.Crosses u v →
      label u.underlyingBlock = label v.underlyingBlock) :
    ∀ p q : Fin (n + 1), |(s.descendingWall i) p| = |(s.descendingWall i) q| → (label ∘ (lemma47ProductBlockLabel (n := n) e)) p = (label ∘ (lemma47ProductBlockLabel (n := n) e)) q := by
  have hsigned (u v : D) (huv : w (s.descendingWall i) u = w (s.descendingWall i) v) :
      label (prescribedWallLabel e u).underlyingBlock = label (prescribedWallLabel e v).underlyingBlock := by
    rcases lt_trichotomy (w (s.descendingFlag i.castSucc) u) (w (s.descendingFlag i.castSucc) v) with hlt | heq | hgt
    · exact hlabel _ _ ((hcross u v).mp ⟨hlt, huv⟩)
    · have he := (s.chamber_sameEigenspaces href i.castSucc.rev u v).mp heq
      have hg : (prescribedWallLabel e u).gradeForm d = (prescribedWallLabel e v).gradeForm d := by
        rw [prescribedWallLabel_gradeForm, prescribedWallLabel_gradeForm,
          signedBlockGradeForm_apply, signedBlockGradeForm_apply]
        exact he
      exact congrArg label (WallGradeLabel.underlyingBlock_eq_of_gradeForm_eq hd hi hg)
    · exact (hlabel _ _ ((hcross v u).mp ⟨hgt, huv.symm⟩)).symm
  intro p q h
  rcases abs_eq_abs.mp h with h | h
  · simpa only [Function.comp_apply, prescribedWallLabel_underlying_inl] using
      hsigned (.inl p) (.inl q) h
  · simpa only [Function.comp_apply, prescribedWallLabel_underlying_inl,
      prescribedWallLabel_underlying_inr] using
      hsigned (.inl p) (.inr q) h

include href in
private theorem prescribedWall_eq_of_originalBlock_eq (p q : Fin (n + 1)) (h : (lemma47ProductBlockLabel (n := n) e) p = (lemma47ProductBlockLabel (n := n) e) q) :
    (s.descendingWall i) p = (s.descendingWall i) q := by
  have hgrade (u : Fin (n + 1)) : (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) u = ((lemma47ProductBlockLabel (n := n) e) u).elim 0 d := by
    obtain ⟨u, rfl⟩ := e.surjective u
    cases u <;> simp [lemma47SplitAxis, lemma47ProductBlockLabel]
  have hx : (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) p = (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) q := by rw [hgrade p, hgrade q, h]
  have ha : w (s.descendingFlag i.castSucc) (.inl p) = w (s.descendingFlag i.castSucc) (.inl q) :=
    (s.chamber_sameEigenspaces href i.castSucc.rev _ _).2 hx
  exact s.descendingWall_eq_of_fine_eq i (.inl ha)

private theorem prescribedWallLabel_of_originalBlock (p : Fin (n + 1)) (q : J)
    (h : (lemma47ProductBlockLabel (n := n) e) p = some q) :
    prescribedWallLabel e (.inl p) = .positive q ∧ prescribedWallLabel e (.inr p) = .negative q := by
  obtain ⟨p,rfl⟩ := e.surjective p
  rcases p with p | ⟨k,u⟩
  · simp [lemma47ProductBlockLabel] at h
  · simp only [lemma47ProductBlockLabel, Equiv.symm_apply_apply, Option.some.injEq] at h
    subst k
    simp [prescribedWallLabel]

include hd hi href in
/-- The absolute coarse eigenspaces of an exchange have exactly the
prescribed block labels. In a sum comparison the opposite signed
axis gives the equality of absolute grades. -/
theorem prescribedWall_abs_eq_iff_exchangeBlockMap
    (p q : J) (hne : p ≠ q) (sumWall : Bool)
    (hcross : ∀ u v : D, (w (s.descendingFlag i.castSucc) u < w (s.descendingFlag i.castSucc) v ∧ w (s.descendingWall i) u = w (s.descendingWall i) v) ↔
      (if sumWall then ComplementaryRootSignature.sumFixed p q else .difference p q).Crosses
        (prescribedWallLabel e u) (prescribedWallLabel e v))
    (u v : Fin (n + 1)) :
    |(s.descendingWall i) u| = |(s.descendingWall i) v| ↔ ComplementaryRootSignature.exchangeBlockMap p q hne ((lemma47ProductBlockLabel (n := n) e) u) =
      ComplementaryRootSignature.exchangeBlockMap p q hne ((lemma47ProductBlockLabel (n := n) e) v) := by
  let L := ComplementaryRootSignature.exchangeBlockMap p q hne
  let active := some (⟨p,hne⟩ : {i : J // i ≠ q})
  constructor
  · apply prescribedWall_abs_eq_blockMap e d S hd hi s href i L _ hcross
    intro u v h
    cases sumWall
    · exact ComplementaryRootSignature.exchangeBlockMap_eq_of_difference_crosses hne h
    · exact ComplementaryRootSignature.exchangeBlockMap_eq_of_sumFixed_crosses hne h
  · intro h
    by_cases he : (lemma47ProductBlockLabel (n := n) e) u = (lemma47ProductBlockLabel (n := n) e) v
    · exact congrArg abs (prescribedWall_eq_of_originalBlock_eq e d S s href i u v he)
    have hu : L ((lemma47ProductBlockLabel (n := n) e) u) = active := by
      by_contra hz
      exact he (ComplementaryRootSignature.exchangeBlockMap_off_active p q hne hz h)
    have hv : L ((lemma47ProductBlockLabel (n := n) e) v) = active := h.symm.trans hu
    have hactive (v : Option J) : L v = active → v = some p ∨ v = some q := by
      intro h
      cases v with
      | none =>
        change none = active at h
        simp [active] at h
      | some v =>
        rcases (splitExchangeWallLabels_eq_active p q hne v).1 h with rfl | rfl
        · exact .inl rfl
        · exact .inr rfl
    have hswap (u v : Fin (n + 1)) (hu : (lemma47ProductBlockLabel (n := n) e) u = some p) (hv : (lemma47ProductBlockLabel (n := n) e) v = some q) :
        |(s.descendingWall i) u| = |(s.descendingWall i) v| := by
      obtain ⟨hp,_⟩ := prescribedWallLabel_of_originalBlock e u p hu
      obtain ⟨hq,hq'⟩ := prescribedWallLabel_of_originalBlock e v q hv
      cases sumWall
      · exact congrArg abs (((hcross (.inl v) (.inl u)).2 (.inr ⟨hq,hp⟩)).2.symm)
      · have hy : -(s.descendingWall i) v = (s.descendingWall i) u := ((hcross (.inr v) (.inl u)).2 (.inr ⟨hq',hp⟩)).2
        simpa only [abs_neg] using congrArg abs hy.symm
    rcases hactive _ hu with hu | hu <;> rcases hactive _ hv with hv | hv
    · exact (he (hu.trans hv.symm)).elim
    · exact hswap u v hu hv
    · exact (hswap v u hv hu).symm
    · exact (he (hu.trans hv.symm)).elim

include hd hi href in
/-- At the end wall the compact block at grade zero is the original
residual block together with the specified moving line. -/
theorem prescribedWall_abs_eq_iff_endBlockMap
    (p : J)
    (hcross : ∀ u v : D, (w (s.descendingFlag i.castSucc) u < w (s.descendingFlag i.castSucc) v ∧ w (s.descendingWall i) u = w (s.descendingWall i) v) ↔
      (ComplementaryRootSignature.end p).Crosses (prescribedWallLabel e u) (prescribedWallLabel e v))
    (u v : Fin (n + 1)) :
    |(s.descendingWall i) u| = |(s.descendingWall i) v| ↔ ComplementaryRootSignature.endBlockMap p ((lemma47ProductBlockLabel (n := n) e) u) =
      ComplementaryRootSignature.endBlockMap p ((lemma47ProductBlockLabel (n := n) e) v) := by
  let L := ComplementaryRootSignature.endBlockMap p
  constructor
  · exact prescribedWall_abs_eq_blockMap e d S hd hi s href i L (.end p) hcross
      (fun _ _ h ↦ ComplementaryRootSignature.endBlockMap_eq_of_crosses h) u v
  · intro h
    by_cases he : (lemma47ProductBlockLabel (n := n) e) u = (lemma47ProductBlockLabel (n := n) e) v
    · exact congrArg abs (prescribedWall_eq_of_originalBlock_eq e d S s href i u v he)
    have hu : L ((lemma47ProductBlockLabel (n := n) e) u) = none := by
      by_contra hz
      exact he (ComplementaryRootSignature.endBlockMap_off_active p hz h)
    have hv : L ((lemma47ProductBlockLabel (n := n) e) v) = none := h.symm.trans hu
    have hactive (v : Option J) : L v = none → v = none ∨ v = some p := by
      intro h
      cases v with
      | none => exact .inl rfl
      | some v => exact .inr (congrArg some ((splitEndWallLabels_eq_none p v).1 h))
    have hzero (v : Fin (n + 1)) (hv : (lemma47ProductBlockLabel (n := n) e) v = none) : (s.descendingWall i) v = 0 := by
      obtain ⟨v,rfl⟩ := e.surjective v
      rcases v with v | ⟨j,u⟩
      · have h : w (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) (.inl (e (.inl v))) = w (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) (.inr (e (.inl v))) := by
          simp [lemma47SplitAxis,OrdinaryInduction.splitDiagonalWeights]
        have ha := (s.chamber_sameEigenspaces href i.castSucc.rev _ _).2 h
        have hy' := s.descendingWall_eq_of_fine_eq i (.inl ha)
        change (s.descendingWall i) (e (.inl v)) = -(s.descendingWall i) (e (.inl v)) at hy'
        linarith
      · simp [lemma47ProductBlockLabel] at hv
    have hline (v : Fin (n + 1)) (hv : (lemma47ProductBlockLabel (n := n) e) v = some p) : (s.descendingWall i) v = 0 := by
      obtain ⟨hp,hp'⟩ := prescribedWallLabel_of_originalBlock e v p hv
      have he := ((hcross (.inr v) (.inl v)).2 (.inr (.inr ⟨hp',hp⟩))).2
      change -(s.descendingWall i) v = (s.descendingWall i) v at he
      linarith
    have hZ (v : Fin (n + 1)) (hv : L ((lemma47ProductBlockLabel (n := n) e) v) = none) : (s.descendingWall i) v = 0 :=
      (hactive _ hv).elim (hzero v) (hline v)
    rw [hZ u hu,hZ v hv]

end Prescribed

end ClassicalFPP.SectionFour
