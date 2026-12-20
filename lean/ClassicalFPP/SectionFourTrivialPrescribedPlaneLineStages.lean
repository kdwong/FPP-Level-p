import ClassicalFPP.SectionFourTrivialPrescribedWallSequence
import ClassicalFPP.SectionFourTrivialPlaneAssociatedEvaluation
import ClassicalFPP.SectionFourTrivialComplementaryParameters

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour

variable {n m R j b : ℕ}

local notation "J" => Lemma47SplitBlock R j b
local notation "I" => @lemma47SplitBlockAxes R j b
local notation "Ax" => Fin n ⊕ Fin n
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

variable (f : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (p₀ : Fin R) (ℓ₀ : Fin b)

local notation "P" => (Sum.inl p₀ : J)
local notation "L" => (Sum.inr (Sum.inr ℓ₀) : J)
local notation "ℓ" => prescribedWallLabel f

include f in
/-- The actual three axes of the plane-and-line factor, with the line
placed last. -/
def prescribedPlaneLineAxes (p₀ : Fin R) (ℓ₀ : Fin b) : Fin 3 ↪ Fin n where
  toFun := Fin.lastCases (f (.inr ⟨.inr (.inr ℓ₀), 0⟩))
    (fun i ↦ f (.inr ⟨.inl p₀, i⟩))
  inj' := by
    intro i k h
    induction i using Fin.lastCases <;> induction k using Fin.lastCases
    all_goals simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
    · rfl
    · exact (Sum.inr_ne_inl
        (congrArg Sigma.fst (Sum.inr.inj (f.injective h)))).elim
    · exact (Sum.inl_ne_inr
        (congrArg Sigma.fst (Sum.inr.inj (f.injective h)))).elim
    · exact congrArg Fin.castSucc (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj (f.injective h))).2)

local notation "a" => prescribedPlaneLineAxes f p₀ ℓ₀

/-- Complete the active ordered axes by the actual complementary axes. -/
def prescribedPlaneLineFrame :
    Fin 3 ⊕ {i : Fin n // i ∉ Set.range (prescribedPlaneLineAxes f p₀ ℓ₀)} ≃ Fin n :=
  Equiv.ofBijective (Sum.elim a Subtype.val) (by
    constructor
    · intro i j h
      cases i with
      | inl i =>
        cases j with
        | inl j => exact congrArg Sum.inl ((a).injective h)
        | inr j => exact (j.property ⟨i,h⟩).elim
      | inr i =>
        cases j with
        | inl j => exact (i.property ⟨j,h.symm⟩).elim
        | inr j => exact congrArg Sum.inr (Subtype.ext h)
    · intro i
      by_cases hi : i ∈ Set.range a
      · obtain ⟨j,rfl⟩ := hi
        exact ⟨.inl j,rfl⟩
      · exact ⟨.inr ⟨i,hi⟩,rfl⟩)

local notation "e" => prescribedPlaneLineFrame f p₀ ℓ₀

@[simp] theorem prescribedPlaneLineFrame_plane (i : Fin 2) :
    e (.inl i.castSucc) = f (.inr ⟨P,i⟩) := by
  simp [prescribedPlaneLineFrame, prescribedPlaneLineAxes]

include p₀ in
@[simp] theorem prescribedPlaneLineFrame_line :
    e (.inl 2) = f (.inr ⟨L,0⟩) := by
  change prescribedPlaneLineAxes f p₀ ℓ₀ (Fin.last 2) = f (.inr ⟨L, 0⟩)
  change @Fin.lastCases 2 (fun _ ↦ Fin n) (f (.inr ⟨L, 0⟩))
    (fun i ↦ f (.inr ⟨P, i⟩)) (Fin.last 2) = _
  exact Fin.lastCases_last

include f in
/-- Reverse both plane axes for a sum wall. In the descending direction
the moving line then has the larger grade in both cases. -/
def prescribedPlaneLineSign (p₀ : Fin R) (sumWall : Bool) (i : Fin n) : Bool :=
  match f.symm i with
  | .inr ⟨.inl p, _⟩ => if p = p₀ then sumWall else false
  | _ => false

local notation "ε" => prescribedPlaneLineSign f p₀
local notation:max "u" s:arg i:arg => exchangeSignedAxes (ε s) (Sum.inl (e (Sum.inl i)))

@[simp] theorem prescribedPlaneLineSign_plane (s : Bool) (i : Fin 2) :
    ε s (e (.inl i.castSucc)) = s := by
  simp [prescribedPlaneLineSign]

@[simp] theorem prescribedPlaneLineSign_line (s : Bool) :
    ε s (e (.inl 2)) = false := by
  simp [prescribedPlaneLineSign]

theorem prescribedPlaneLineLabel_plane (s : Bool) (i : Fin 2) :
    ℓ (u s i.castSucc) = if s then .negative P else .positive P := by
  cases s <;> simp [exchangeSignedAxes, prescribedPlaneLineSign, prescribedWallLabel]

theorem prescribedPlaneLineLabel_line (s : Bool) :
    ℓ (u s 2) = .positive L := by
  simp [exchangeSignedAxes, prescribedPlaneLineSign, prescribedWallLabel]

/-- The two root signatures corresponding to a fixed discrete plane. -/
def prescribedPlaneLineRoot (p₀ : Fin R) (ℓ₀ : Fin b) (s : Bool) : ComplementaryRootSignature J :=
  if s then .sumFixed (.inr (.inr ℓ₀)) (.inl p₀)
  else .difference (.inr (.inr ℓ₀)) (.inl p₀)

theorem prescribedPlaneLineRoot_activeParameter (s : Bool) (ν : J → ℂ) :
    (prescribedPlaneLineRoot p₀ ℓ₀ s).activeParameter ν =
      ν L - (if s then -ν P else ν P) := by
  cases s <;> simp [prescribedPlaneLineRoot, ComplementaryRootSignature.activeParameter]

/-- The potential zero and pole of the raised plane transition are
excluded by the bound on this prescribed signed root. -/
theorem prescribedPlaneLine_transition_regular
    (s : Bool) (ν : J → ℂ) (m₀ : ℕ) (k : Fin R → ℕ)
    (hgap : (prescribedPlaneLineRoot (j := j) p₀ ℓ₀ s).activeThreshold m₀ k <
      ((prescribedPlaneLineRoot p₀ ℓ₀ s).activeParameter ν).re) :
    let d := ν L - (if s then -ν P else ν P)
    d - ((k p₀ : ℂ) + 1) / 2 ≠ 0 ∧ d + ((k p₀ : ℂ) + 1) / 2 ≠ 0 := by
  intro d
  have hd : ((k p₀ : ℝ) + 1) / 2 < d.re := by
    rw [prescribedPlaneLineRoot_activeParameter] at hgap
    cases s <;> exact hgap
  constructor <;> intro h
  · have he := congrArg Complex.re h
    simp at he
    linarith
  · have he := congrArg Complex.re h
    simp at he
    have h₀ : 0 ≤ (k p₀ : ℝ) := by positivity
    linarith

local notation:max "σ" s:arg => (exchangeSignedAxes (ε s))

private theorem prescribedPlaneLineLabel_signedPlane (s : Bool) (v : Ax) :
    ℓ (σ s v) = (if s then .negative P else .positive P) ↔
      ∃ i : Fin 2, v = .inl (e (.inl i.castSucc)) := by
  constructor
  · intro h
    cases s
    · obtain ⟨i,hi⟩ := (prescribedWallLabel_positive_iff f P _).mp h
      exact ⟨i, (σ false).injective (hi.trans (by simp [exchangeSignedAxes, prescribedPlaneLineSign]))⟩
    · obtain ⟨i,hi⟩ := (prescribedWallLabel_negative_iff f P _).mp h
      exact ⟨i, (σ true).injective (hi.trans (by simp [exchangeSignedAxes, prescribedPlaneLineSign]))⟩
  · rintro ⟨i,rfl⟩
    exact prescribedPlaneLineLabel_plane f p₀ ℓ₀ s i

private theorem prescribedPlaneLineLabel_oppositePlane (s : Bool) (v : Ax) :
    ℓ (σ s v) = (if s then .positive P else .negative P) ↔
      ∃ i : Fin 2, v = .inr (e (.inl i.castSucc)) := by
  constructor
  · intro h
    cases s
    · obtain ⟨i,hi⟩ := (prescribedWallLabel_negative_iff f P _).mp h
      exact ⟨i, (σ false).injective (hi.trans (by simp [exchangeSignedAxes, prescribedPlaneLineSign]))⟩
    · obtain ⟨i,hi⟩ := (prescribedWallLabel_positive_iff f P _).mp h
      exact ⟨i, (σ true).injective (hi.trans (by simp [exchangeSignedAxes, prescribedPlaneLineSign]))⟩
  · rintro ⟨i,rfl⟩
    cases s <;> simp [exchangeSignedAxes, prescribedPlaneLineSign, prescribedWallLabel]

private theorem prescribedPlaneLineLabel_signedLine (s : Bool) (v : Ax) :
    ℓ (σ s v) = .positive L ↔ v = .inl (e (.inl 2)) := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := (prescribedWallLabel_positive_iff f L _).mp h
    have hi₀ : i = 0 := Subsingleton.elim _ _
    rw [hi₀] at hi
    exact (σ s).injective (hi.trans (by simp [exchangeSignedAxes, prescribedPlaneLineSign]))
  · rintro rfl
    exact prescribedPlaneLineLabel_line f p₀ ℓ₀ s

private theorem prescribedPlaneLineLabel_oppositeLine (s : Bool) (v : Ax) :
    ℓ (σ s v) = .negative L ↔ v = .inr (e (.inl 2)) := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := (prescribedWallLabel_negative_iff f L _).mp h
    have hi₀ : i = 0 := Subsingleton.elim _ _
    rw [hi₀] at hi
    exact (σ s).injective (hi.trans (by simp [exchangeSignedAxes, prescribedPlaneLineSign]))
  · rintro rfl
    simp [exchangeSignedAxes, prescribedPlaneLineSign, prescribedWallLabel]

/-- In the signed plane frame the two paired rectangular supports are
exactly the comparisons lost at the wall. -/
theorem prescribedPlaneLineRoot_support (s : Bool) (i j : Ax) :
    (prescribedPlaneLineRoot p₀ ℓ₀ s).Crosses (ℓ (σ s j)) (ℓ (σ s i)) ↔
      ∃ p q : Fin 3, (p = 2 ∧ q ≠ 2) ∧
        ((i = .inl (e (.inl p)) ∧ j = .inl (e (.inl q))) ∨
          (i = .inr (e (.inl q)) ∧ j = .inr (e (.inl p)))) := by
  have h₁ := prescribedPlaneLineLabel_signedPlane f p₀ ℓ₀ s j
  have h₂ := prescribedPlaneLineLabel_oppositePlane f p₀ ℓ₀ s i
  have h₃ := prescribedPlaneLineLabel_signedLine f p₀ ℓ₀ s i
  have h₄ := prescribedPlaneLineLabel_oppositeLine f p₀ ℓ₀ s j
  have he :
      (prescribedPlaneLineRoot p₀ ℓ₀ s).Crosses (ℓ (σ s j)) (ℓ (σ s i)) ↔
      ((∃ i₀ : Fin 2, j = .inl (e (.inl i₀.castSucc))) ∧ i = .inl (e (.inl 2))) ∨
        (j = .inr (e (.inl 2)) ∧ ∃ i₀ : Fin 2, i = .inr (e (.inl i₀.castSucc))) := by
    cases s <;> simp only [prescribedPlaneLineRoot, Bool.false_eq_true,
      if_true, if_false, ComplementaryRootSignature.Crosses] at * <;> tauto
  rw [he]
  constructor
  · rintro (⟨⟨k,hk⟩,hi⟩ | ⟨hj,k,hk⟩)
    · exact ⟨2,k.castSucc,⟨rfl,Fin.castSucc_ne_last _⟩,Or.inl ⟨hi,hk⟩⟩
    · exact ⟨2,k.castSucc,⟨rfl,Fin.castSucc_ne_last _⟩,Or.inr ⟨hk,hj⟩⟩
  · rintro ⟨p,q,⟨rfl,hq⟩,h⟩
    induction q using Fin.lastCases with
    | last => exact (hq rfl).elim
    | cast k =>
      rcases h with ⟨hi,hj⟩ | ⟨hi,hj⟩
      · exact Or.inl ⟨⟨k,hj⟩,hi⟩
      · exact Or.inr ⟨hj,k,hi⟩

/-- The exact crossing support forces the lower plane parabolic in the
source and the upper plane parabolic in the target. The statement
identifies the numerical grades at both associated flags. -/
theorem prescribedPlaneLineStageGrades
    (s : Bool) (g : J → ℝ) (a₀ a₁ y : Fin n → ℝ)
    (hp₀ : ∀ i j : Ax, w a₀ i = w a₀ j ↔ w (lemma47SplitAxis I f g) i = w (lemma47SplitAxis I f g) j)
    (hp₁ : ∀ i j : Ax, w a₁ i = w a₁ j ↔ w (lemma47SplitAxis I f g) i = w (lemma47SplitAxis I f g) j)
    (hcross : ∀ i j : Ax, (w a₀ i < w a₀ j ∧ w y i = w y j) ↔
      (prescribedPlaneLineRoot p₀ ℓ₀ s).Crosses (ℓ i) (ℓ j))
    (hrev : ∀ i j : Ax, (w a₀ i < w a₀ j ∧ w y i = w y j) → w a₁ j < w a₁ i) :
    let q₀ := w a₀ (u s 2)
    let t₀ := w a₀ (u s (0 : Fin 2).castSucc)
    let q₁ := w a₁ (u s 2)
    let t₁ := w a₁ (u s (0 : Fin 2).castSucc)
    t₀ < q₀ ∧ q₁ < t₁ ∧
      (∀ i : Fin 3, w a₀ (u s i) = if i = 2 then q₀ else t₀) ∧
      (∀ i : Fin 3, w a₁ (u s i) = if i = 2 then q₁ else t₁) ∧
      ∀ i j : Fin 3, w y (u s i) = w y (u s j) := by
  intro q₀ t₀ q₁ t₁
  have h (i : Fin 2) : w a₀ (u s i.castSucc) < w a₀ (u s 2) ∧
      w y (u s i.castSucc) = w y (u s 2) := by
    apply (hcross _ _).mpr
    rw [prescribedPlaneLineLabel_plane, prescribedPlaneLineLabel_line]
    cases s <;> simp [prescribedPlaneLineRoot, ComplementaryRootSignature.Crosses]
  have hplane (i : Fin 2) :
      w (lemma47SplitAxis I f g) (u s i.castSucc) =
        w (lemma47SplitAxis I f g) (u s (0 : Fin 2).castSucc) := by
    simp only [← signedBlockGradeForm_apply, ← prescribedWallLabel_gradeForm,
      prescribedPlaneLineLabel_plane]
  refine ⟨(h 0).1, hrev _ _ (h 0), ?_, ?_, ?_⟩
  · intro i
    induction i using Fin.lastCases with
    | last => simp [q₀]
    | cast i =>
      have h0 : i.castSucc ≠ (2 : Fin 3) := Fin.castSucc_ne_last _
      simp only [h0, if_false]
      exact (hp₀ _ _).mpr (hplane i)
  · intro i
    induction i using Fin.lastCases with
    | last => simp [q₁]
    | cast i =>
      have h0 : i.castSucc ≠ (2 : Fin 3) := Fin.castSucc_ne_last _
      simp only [h0, if_false]
      exact (hp₁ _ _).mpr (hplane i)
  · have hc (i : Fin 3) : w y (u s i) = w y (u s 2) := by
      induction i using Fin.lastCases with
      | last => rfl
      | cast i => exact (h i).2
    intro i j
    exact (hc i).trans (hc j).symm

/-- The source and target relative radicals have the opposite
rectangular supports in the same signed frame. -/
theorem prescribedPlaneLineStageSupports
    (s : Bool) (a₀ a₁ y : Fin n → ℝ)
    (hp : ∀ i j : Ax, w a₀ i = w a₀ j ↔ w a₁ i = w a₁ j)
    (hcross : ∀ i j : Ax, (w a₀ i < w a₀ j ∧ w y i = w y j) ↔
      (prescribedPlaneLineRoot p₀ ℓ₀ s).Crosses (ℓ i) (ℓ j))
    (hrev : ∀ i j : Ax, (w a₀ i < w a₀ j ∧ w y i = w y j) → w a₁ j < w a₁ i) :
    (∀ i j : Ax, (w a₀ (σ s j) < w a₀ (σ s i) ∧ w y (σ s i) = w y (σ s j)) ↔
      ∃ p q : Fin 3, (p = 2 ∧ q ≠ 2) ∧
        ((i = .inl (e (.inl p)) ∧ j = .inl (e (.inl q))) ∨
          (i = .inr (e (.inl q)) ∧ j = .inr (e (.inl p))))) ∧
    (∀ i j : Ax, (w a₁ (σ s j) < w a₁ (σ s i) ∧ w y (σ s i) = w y (σ s j)) ↔
      ∃ p q : Fin 3, (q = 2 ∧ p ≠ 2) ∧
        ((i = .inl (e (.inl p)) ∧ j = .inl (e (.inl q))) ∨
          (i = .inr (e (.inl q)) ∧ j = .inr (e (.inl p))))) := by
  have h₀ (i j : Ax) :
      (w a₀ (σ s j) < w a₀ (σ s i) ∧ w y (σ s i) = w y (σ s j)) ↔
      ∃ p q : Fin 3, (p = 2 ∧ q ≠ 2) ∧
        ((i = .inl (e (.inl p)) ∧ j = .inl (e (.inl q))) ∨
          (i = .inr (e (.inl q)) ∧ j = .inr (e (.inl p)))) := by
    rw [eq_comm («a» := w y (σ s i)), hcross]
    exact prescribedPlaneLineRoot_support f p₀ ℓ₀ s i j
  refine ⟨h₀, fun i j ↦ ?_⟩
  have hswap :
      (w a₁ (σ s j) < w a₁ (σ s i) ∧ w y (σ s i) = w y (σ s j)) ↔
        (w a₀ (σ s i) < w a₀ (σ s j) ∧ w y (σ s j) = w y (σ s i)) := by
    constructor
    · rintro ⟨hlt,he⟩
      refine ⟨?_,he.symm⟩
      rcases lt_trichotomy (w a₀ (σ s i)) (w a₀ (σ s j)) with h | h | h
      · exact h
      · exact (hlt.ne ((hp _ _).mp h).symm).elim
      · exact (lt_asymm hlt (hrev _ _ ⟨h,he.symm⟩)).elim
    · rintro ⟨hlt,he⟩
      exact ⟨hrev _ _ ⟨hlt,he.symm⟩, he.symm⟩
  rw [hswap, h₀ j i]
  constructor <;> rintro ⟨p,q,h,hij⟩ <;>
    exact ⟨q,p,h,hij.elim (fun h₀ ↦ Or.inl h₀.symm) (fun h₁ ↦ Or.inr h₁.symm)⟩

end ClassicalFPP.SectionFour
