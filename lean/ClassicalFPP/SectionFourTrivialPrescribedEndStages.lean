import ClassicalFPP.SectionFourTrivialPrescribedWallSequence
import ClassicalFPP.SectionFourTrivialEndNativeRadical

noncomputable section

open scoped Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour

open SplitSymplecticEnd

variable {n m R j b : ℕ}

local notation "J" => Lemma47SplitBlock R j b
local notation "I" => @lemma47SplitBlockAxes R j b
local notation "Ax" => Fin n ⊕ Fin n
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "i" => Fin.last m
local notation "Plus" => (Sum.inl i : Fin (m + 1) ⊕ Fin (m + 1))
local notation "Minus" => (Sum.inr i : Fin (m + 1) ⊕ Fin (m + 1))

variable (f : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n) (z₀ : Fin b)

local notation "L" => (Sum.inr (Sum.inr z₀) : J)
local notation "ℓ" => prescribedWallLabel f

/-- The active end coordinates retain the order of the original
residual axes, with the moving line as the last coordinate. -/
def prescribedEndAxes : Fin (m + 1) ↪ Fin n where
  toFun := Fin.lastCases (f (.inr ⟨L,0⟩)) (fun k ↦ f (.inl k))
  inj' := by
    intro a b h
    induction a using Fin.lastCases <;> induction b using Fin.lastCases
    all_goals simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
    · rfl
    · exact (Sum.inr_ne_inl (f.injective h)).elim
    · exact (Sum.inl_ne_inr (f.injective h)).elim
    · exact congrArg Fin.castSucc (Sum.inl.inj (f.injective h))

local notation "α" => prescribedEndAxes f z₀

/-- The active end coordinates together with the original complementary
axes give a frame of the defining space. -/
def prescribedEndFrame : Fin (m + 1) ⊕ {k : Fin n // k ∉ Set.range α} ≃ Fin n :=
  (Equiv.sumCongr (Equiv.ofInjective α (α).injective) (Equiv.refl _)).trans (Equiv.Set.sumCompl _)

local notation "e" => prescribedEndFrame f z₀

@[simp] theorem prescribedEndFrame_residual (k : Fin m) :
    e (.inl k.castSucc) = f (.inl k) := by
  change @Fin.lastCases m (fun _ ↦ Fin n) (f (.inr ⟨L, 0⟩))
    (fun k ↦ f (.inl k)) k.castSucc = _
  exact Fin.lastCases_castSucc k

@[simp] theorem prescribedEndFrame_line :
    e (.inl i) = f (.inr ⟨L,0⟩) := by
  change @Fin.lastCases m (fun _ ↦ Fin n) (f (.inr ⟨L, 0⟩))
    (fun k ↦ f (.inl k)) (Fin.last m) = _
  exact Fin.lastCases_last

/-- Identify the original residual axis set with the complement of
the last axis in the active end space. -/
def prescribedEndResidualAxes (m : ℕ) : Fin m ≃ {k : Fin (m + 1) // k ≠ Fin.last m} :=
  Equiv.ofBijective (fun k ↦ ⟨k.castSucc, Fin.castSucc_ne_last k⟩) (by
    constructor
    · intro k j h
      have hh := congrArg Subtype.val h
      exact Fin.castSucc_injective m hh
    · rintro ⟨k,hk⟩
      induction k using Fin.lastCases with
      | last => exact (hk rfl).elim
      | cast k => exact ⟨k,rfl⟩)

@[simp] theorem prescribedEndResidualAxes_apply (k : Fin m) :
    (prescribedEndResidualAxes m k).val = k.castSucc := rfl

/-- On the target side of an end crossing reverse the active line,
fixing all original residual axes. -/
def prescribedEndSign (rev : Bool) (k : Fin n) : Bool :=
  if k = e (.inl i) then rev else false

local notation:max "ε" s:arg => prescribedEndSign f z₀ s
local notation:max "σ" s:arg => (exchangeSignedAxes (ε s))
local notation "ι" => (fun k : Fin (m + 1) ⊕ Fin (m + 1) ↦ endBlockAxes e (Sum.inl k))

@[simp] theorem prescribedEndSign_residual (s : Bool) (k : Fin m) :
    ε s (e (.inl k.castSucc)) = false := by
  simp [prescribedEndSign]

@[simp] theorem prescribedEndSign_line (s : Bool) : ε s (e (.inl i)) = s := by
  simp [prescribedEndSign]

@[local simp] private theorem prescribedEndSign_originalResidual (s : Bool) (k : Fin m) :
    ε s (f (.inl k)) = false :=
  (congrArg (ε s) (prescribedEndFrame_residual f z₀ k)).symm.trans
    (prescribedEndSign_residual f z₀ s k)

@[local simp] private theorem prescribedEndSign_originalLine (s : Bool) :
    ε s (f (.inr ⟨L, 0⟩)) = s :=
  (congrArg (ε s) (prescribedEndFrame_line f z₀)).symm.trans
    (prescribedEndSign_line f z₀ s)

private theorem prescribedEndLabel_plus (s : Bool) (a : Ax) :
    ℓ (σ s a) = (if s then .negative L else .positive L) ↔ a = ι Plus := by
  constructor
  · intro h
    cases s
    · obtain ⟨k,hk⟩ := (prescribedWallLabel_positive_iff f L _).mp h
      have h0 : k = 0 := Subsingleton.elim _ _
      rw [h0] at hk
      apply (σ false).injective
      rw [hk]
      simp [endBlockAxes, Equiv.sumSumSumComm, exchangeSignedAxes]
    · obtain ⟨k,hk⟩ := (prescribedWallLabel_negative_iff f L _).mp h
      have h0 : k = 0 := Subsingleton.elim _ _
      rw [h0] at hk
      apply (σ true).injective
      rw [hk]
      simp [endBlockAxes, Equiv.sumSumSumComm, exchangeSignedAxes]
  · rintro rfl
    cases s <;> simp [endBlockAxes, Equiv.sumSumSumComm, exchangeSignedAxes, prescribedWallLabel]

private theorem prescribedEndLabel_minus (s : Bool) (a : Ax) :
    ℓ (σ s a) = (if s then .positive L else .negative L) ↔ a = ι Minus := by
  constructor
  · intro h
    cases s
    · obtain ⟨k,hk⟩ := (prescribedWallLabel_negative_iff f L _).mp h
      have h0 : k = 0 := Subsingleton.elim _ _
      rw [h0] at hk
      apply (σ false).injective
      rw [hk]
      simp [endBlockAxes, Equiv.sumSumSumComm, exchangeSignedAxes]
    · obtain ⟨k,hk⟩ := (prescribedWallLabel_positive_iff f L _).mp h
      have h0 : k = 0 := Subsingleton.elim _ _
      rw [h0] at hk
      apply (σ true).injective
      rw [hk]
      simp [endBlockAxes, Equiv.sumSumSumComm, exchangeSignedAxes]
  · rintro rfl
    cases s <;> simp [endBlockAxes, Equiv.sumSumSumComm, exchangeSignedAxes, prescribedWallLabel]

private theorem prescribedEndLabel_zero (s : Bool) (a : Ax) :
    ℓ (σ s a) = .zero ↔ ∃ k, k ≠ Plus ∧ k ≠ Minus ∧ a = ι k := by
  constructor
  · intro h
    obtain ⟨k,hk | hk⟩ := (prescribedWallLabel_zero_iff f _).mp h
    · refine ⟨.inl k.castSucc,by simp,by simp,?_⟩
      apply (σ s).injective
      rw [hk]
      simp [endBlockAxes, Equiv.sumSumSumComm, exchangeSignedAxes]
    · refine ⟨.inr k.castSucc,by simp,by simp,?_⟩
      apply (σ s).injective
      rw [hk]
      simp [endBlockAxes, Equiv.sumSumSumComm, exchangeSignedAxes]
  · rintro ⟨k,hp,hn,rfl⟩
    rcases k with k | k
    · induction k using Fin.lastCases with
      | last => exact (hp rfl).elim
      | cast k =>
        simp [endBlockAxes, Equiv.sumSumSumComm, exchangeSignedAxes, prescribedWallLabel]
    · induction k using Fin.lastCases with
      | last => exact (hn rfl).elim
      | cast k =>
        simp [endBlockAxes, Equiv.sumSumSumComm, exchangeSignedAxes, prescribedWallLabel]

/-- In the indicated signed coordinates the comparisons changed at an
end wall are exactly the root support of the end radical. -/
theorem prescribedEndRoot_support (s : Bool) (a b : Ax) :
    (if s then (ComplementaryRootSignature.end L).Crosses (ℓ (σ s a)) (ℓ (σ s b))
      else (ComplementaryRootSignature.end L).Crosses (ℓ (σ s b)) (ℓ (σ s a))) ↔
      ∃ u v, a = ι u ∧ b = ι v ∧ nativeEndRootSupport i u v := by
  have h :
      (if s then (ComplementaryRootSignature.end L).Crosses (ℓ (σ s a)) (ℓ (σ s b))
        else (ComplementaryRootSignature.end L).Crosses (ℓ (σ s b)) (ℓ (σ s a))) ↔
      (a = ι Plus ∧ b = ι Minus) ∨
      (a = ι Plus ∧ ∃ v, v ≠ Plus ∧ v ≠ Minus ∧ b = ι v) ∨
      (b = ι Minus ∧ ∃ u, u ≠ Plus ∧ u ≠ Minus ∧ a = ι u) := by
    have haPlus := prescribedEndLabel_plus f z₀ s a
    have hbMinus := prescribedEndLabel_minus f z₀ s b
    have ha₀ := prescribedEndLabel_zero f z₀ s a
    have hb₀ := prescribedEndLabel_zero f z₀ s b
    cases s
    · simp only [Bool.false_eq_true, if_false, ComplementaryRootSignature.Crosses]
        at haPlus hbMinus ⊢
      rw [haPlus, hbMinus, ha₀, hb₀]
      constructor
      · rintro (h | h | h)
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h.symm)
        · exact Or.inl h.symm
      · rintro (h | h | h)
        · exact Or.inr (Or.inr h.symm)
        · exact Or.inr (Or.inl h.symm)
        · exact Or.inl h
    · simp only [if_true, ComplementaryRootSignature.Crosses] at haPlus hbMinus ⊢
      rw [haPlus, hbMinus, ha₀, hb₀]
      constructor
      · rintro (h | h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h.symm)
        · exact Or.inl h
      · rintro (h | h | h)
        · exact Or.inr (Or.inr h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h.symm)
  rw [h]
  constructor
  · rintro (⟨ha,hb⟩ | ⟨ha,v,hp,_,hb⟩ | ⟨hb,u,_,hn,ha⟩)
    · exact ⟨Plus,Minus,ha,hb,Or.inl ⟨rfl,Sum.inr_ne_inl⟩⟩
    · exact ⟨Plus,v,ha,hb,Or.inl ⟨rfl,hp⟩⟩
    · exact ⟨u,Minus,ha,hb,Or.inr ⟨rfl,hn⟩⟩
  · rintro ⟨u,v,ha,hb,h⟩
    rcases h with ⟨rfl,hp⟩ | ⟨rfl,hn⟩
    · by_cases hv : v = Minus
      · subst v
        exact Or.inl ⟨ha,hb⟩
      · exact Or.inr (Or.inl ⟨ha,v,hp,hv,hb⟩)
    · by_cases hu : u = Plus
      · subst u
        exact Or.inl ⟨ha,hb⟩
      · exact Or.inr (Or.inr ⟨hb,u,hu,hn,ha⟩)

/-- Both adjacent flags have the positive native end grading after the
specified change of orientation on the target. The coarser flag has
zero grade on the full end block. -/
theorem prescribedEndStageGrades
    (g : J → ℝ) (a₀ a₁ y : Fin n → ℝ)
    (hp₀ : ∀ a b : Ax, w a₀ a = w a₀ b ↔ w (lemma47SplitAxis I f g) a = w (lemma47SplitAxis I f g) b)
    (hp₁ : ∀ a b : Ax, w a₁ a = w a₁ b ↔ w (lemma47SplitAxis I f g) a = w (lemma47SplitAxis I f g) b)
    (hcross : ∀ a b : Ax, (w a₀ a < w a₀ b ∧ w y a = w y b) ↔
      (ComplementaryRootSignature.end L).Crosses (ℓ a) (ℓ b))
    (hrev : ∀ a b : Ax, (w a₀ a < w a₀ b ∧ w y a = w y b) → w a₁ b < w a₁ a) :
    let d₀ := w a₀ (σ false (ι Plus))
    let d₁ := w a₁ (σ true (ι Plus))
    0 < d₀ ∧ 0 < d₁ ∧
      (∀ k, w a₀ (σ false (ι k)) = if k = Plus then d₀ else if k = Minus then -d₀ else 0) ∧
      (∀ k, w a₁ (σ true (ι k)) = if k = Plus then d₁ else if k = Minus then -d₁ else 0) ∧
      ∀ s k, w y (σ s (ι k)) = 0 := by
  intro d₀ d₁
  let v := e (.inl i)
  have hMinus : ℓ (.inr v) = .negative L := by
    simp [v, prescribedWallLabel]
  have hPlus : ℓ (.inl v) = .positive L := by
    simp [v, prescribedWallLabel]
  have h : w a₀ (.inr v) < w a₀ (.inl v) ∧ w y (.inr v) = w y (.inl v) :=
    (hcross _ _).mpr (Or.inr (Or.inr ⟨hMinus,hPlus⟩))
  have hn (a : Fin n → ℝ) (k : Fin n) : w a (.inr k) = -w a (.inl k) := rfl
  have hy : w y (.inl v) = 0 := by
    have h := h.2
    rw [hn] at h
    linarith
  have hd₀ : 0 < w a₀ (.inl v) := by
    have h := h.1
    rw [hn] at h
    linarith
  have hd₁ : 0 < w a₁ (.inr v) := by
    have h := hrev _ _ h
    rw [hn] at h ⊢
    linarith
  have hsPlus (s : Bool) : σ s (ι Plus) = if s then .inr v else .inl v := by
    cases s <;> simp [v, endBlockAxes, Equiv.sumSumSumComm, exchangeSignedAxes]
  have hsMinus (s : Bool) : σ s (ι Minus) = if s then .inl v else .inr v := by
    cases s <;> simp [v, endBlockAxes, Equiv.sumSumSumComm, exchangeSignedAxes]
  have hr (a : Fin n → ℝ)
      (hp : ∀ k l : Ax, w a k = w a l ↔ w (lemma47SplitAxis I f g) k = w (lemma47SplitAxis I f g) l)
      (k : Fin m) : w a (.inl (f (.inl k))) = 0 := by
    have he := (hp (.inl (f (.inl k))) (.inr (f (.inl k)))).mpr
      (by simp [OrdinaryInduction.splitDiagonalWeights, lemma47SplitAxis])
    rw [hn] at he
    linarith
  have hyr (s : Bool) (k : Fin (m + 1) ⊕ Fin (m + 1))
      (hplus : k ≠ Plus) (hminus : k ≠ Minus) : w y (σ s (ι k)) = 0 := by
    have hzero := (prescribedEndLabel_zero f z₀ s (ι k)).mpr ⟨k,hplus,hminus,rfl⟩
    have h := (hcross (σ s (ι k)) (.inl v)).mpr (Or.inr (Or.inl ⟨hzero,hPlus⟩))
    exact h.2.trans hy
  have hStage (a : Fin n → ℝ) (s : Bool)
      (hp : ∀ k l : Ax, w a k = w a l ↔ w (lemma47SplitAxis I f g) k = w (lemma47SplitAxis I f g) l)
      (k : Fin (m + 1) ⊕ Fin (m + 1)) :
      w a (σ s (ι k)) = if k = Plus then w a (σ s (ι Plus))
        else if k = Minus then -w a (σ s (ι Plus)) else 0 := by
    rcases k with k | k
    · induction k using Fin.lastCases with
      | last => simp
      | cast k =>
        simpa [endBlockAxes, Equiv.sumSumSumComm, exchangeSignedAxes] using hr a hp k
    · induction k using Fin.lastCases with
      | last =>
        rw [if_neg Sum.inr_ne_inl, if_pos rfl, hsPlus, hsMinus]
        cases s <;> simp [hn]
      | cast k =>
        simpa [endBlockAxes, Equiv.sumSumSumComm, exchangeSignedAxes, hn] using
          (congrArg Neg.neg (hr a hp k))
  refine ⟨by simpa [d₀,hsPlus] using hd₀, by simpa [d₁,hsPlus] using hd₁,
    hStage a₀ false hp₀, hStage a₁ true hp₁, ?_⟩
  intro s k
  by_cases h₁ : k = Plus
  · subst k
    rw [hsPlus]
    cases s <;> simp [hy, hn]
  · by_cases h₂ : k = Minus
    · subst k
      rw [hsMinus]
      cases s <;> simp [hy, hn]
    · exact hyr s k h₁ h₂

/-- Exact relative-radical support for the normalized operators on both
adjacent end flags. The target support is expressed after reversing
the active axis. -/
theorem prescribedEndStageSupports
    (a₀ a₁ y : Fin n → ℝ) (hp : ∀ a b : Ax, w a₀ a = w a₀ b ↔ w a₁ a = w a₁ b)
    (hcross : ∀ a b : Ax, (w a₀ a < w a₀ b ∧ w y a = w y b) ↔
      (ComplementaryRootSignature.end L).Crosses (ℓ a) (ℓ b))
    (hrev : ∀ a b : Ax, (w a₀ a < w a₀ b ∧ w y a = w y b) → w a₁ b < w a₁ a) :
    ∀ s (a b : Ax),
      let g := if s then a₁ else a₀
      (w g (σ s b) < w g (σ s a) ∧ w y (σ s a) = w y (σ s b)) ↔
        ∃ u v, a = ι u ∧ b = ι v ∧ nativeEndRootSupport i u v := by
  intro s a b g
  rw [← prescribedEndRoot_support f z₀ s a b]
  cases s
  · rw [show g = a₀ from rfl, eq_comm (a := w y (σ false a)), hcross]
    rfl
  · rw [show g = a₁ from rfl]
    change (_ ∧ _) ↔ (ComplementaryRootSignature.end L).Crosses (ℓ (σ true a)) (ℓ (σ true b))
    rw [← hcross]
    constructor
    · rintro ⟨hlt,he⟩
      refine ⟨?_,he⟩
      rcases lt_trichotomy (w a₀ (σ true a)) (w a₀ (σ true b)) with h | h | h
      · exact h
      · exact (hlt.ne ((hp _ _).mp h).symm).elim
      · exact (lt_asymm hlt (hrev _ _ ⟨h,he.symm⟩)).elim
    · rintro ⟨hlt,he⟩
      exact ⟨hrev _ _ ⟨hlt,he⟩,he⟩

end ClassicalFPP.SectionFour
