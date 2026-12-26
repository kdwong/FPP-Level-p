import ClassicalFPP.SectionFourTrivialComplementaryRootSignature

/-! The complementary walls of the prescribed enlarged ordinary standard module. -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

open WallGradeLabel ComplementaryRootSignature

variable {n m R j b : ℕ}

local notation "J" => Lemma47SplitBlock R j b
local notation "I" => (@lemma47SplitBlockAxes R j b)
local notation "Ax" => Fin n ⊕ Fin n
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

local notation "axes" e:max S:max => (Finset.map (plateauTrivialLineAxis e) S)
local notation "slopes" e:max S:max => (trivialLineMovingGrading (axes e S))

/-- The positive block labels, negative block labels and residual
symplectic label of the actual original axes. -/
def prescribedWallLabel (e : Fin m ⊕ Sigma I ≃ Fin n) (a : Ax) : WallGradeLabel J :=
  Sum.elim (fun i ↦ Sum.elim (fun _ : Fin m ↦ WallGradeLabel.zero)
    (fun p : Sigma I ↦ WallGradeLabel.positive p.1) (Equiv.symm e i))
    (fun i ↦ Sum.elim (fun _ : Fin m ↦ WallGradeLabel.zero)
      (fun p : Sigma I ↦ WallGradeLabel.negative p.1) (Equiv.symm e i)) a

theorem prescribedWallLabel_positive_iff (e : Fin m ⊕ Sigma I ≃ Fin n) (j₀ : J) (v : Ax) :
    prescribedWallLabel e v = .positive j₀ ↔ ∃ i : I j₀, v = .inl (e (.inr ⟨j₀,i⟩)) := by
  constructor
  · intro h
    rcases v with v | v <;> obtain ⟨v,rfl⟩ := e.surjective v <;> rcases v with v | ⟨q,i⟩ <;>
      simp only [prescribedWallLabel, Sum.elim_inl, Sum.elim_inr, Equiv.symm_apply_apply] at h
    · cases h
    · cases h
      exact ⟨i,rfl⟩
    · cases h
    · cases h
  · rintro ⟨i,rfl⟩
    simp [prescribedWallLabel]

theorem prescribedWallLabel_negative_iff (e : Fin m ⊕ Sigma I ≃ Fin n) (j₀ : J) (v : Ax) :
    prescribedWallLabel e v = .negative j₀ ↔ ∃ i : I j₀, v = .inr (e (.inr ⟨j₀,i⟩)) := by
  constructor
  · intro h
    rcases v with v | v <;> obtain ⟨v,rfl⟩ := e.surjective v <;> rcases v with v | ⟨q,i⟩ <;>
      simp only [prescribedWallLabel, Sum.elim_inl, Sum.elim_inr, Equiv.symm_apply_apply] at h
    · cases h
    · cases h
    · cases h
    · cases h
      exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    simp [prescribedWallLabel]

/-- The zero label describes the two signed copies of the original
residual axes. -/
theorem prescribedWallLabel_zero_iff (e : Fin m ⊕ Sigma I ≃ Fin n) (v : Ax) :
    prescribedWallLabel e v = .zero ↔ ∃ i : Fin m, v = .inl (e (.inl i)) ∨ v = .inr (e (.inl i)) := by
  constructor
  · intro h
    rcases v with v | v <;> obtain ⟨v,rfl⟩ := e.surjective v <;> rcases v with i | ⟨j,v⟩ <;>
      simp only [prescribedWallLabel, Sum.elim_inl, Sum.elim_inr, Equiv.symm_apply_apply] at h
    · exact ⟨i,Or.inl rfl⟩
    · cases h
    · exact ⟨i,Or.inr rfl⟩
    · cases h
  · rintro ⟨i,rfl | rfl⟩ <;> simp [prescribedWallLabel]

/-- The moving subset of the fine Levi blocks. -/
def prescribedWallMovingBlocks (S : Finset (Fin b)) : Finset J :=
  Finset.image (fun a ↦ Sum.inr (Sum.inr a)) S

local notation "movingBlocks" S:max => (prescribedWallMovingBlocks (R := R) (j := j) S)

private theorem mem_prescribedWallMovingAxes
    (e : Fin m ⊕ Sigma I ≃ Fin n) (S : Finset (Fin b)) (a : Sigma I) :
    e (.inr a) ∈ (axes e S) ↔ a.1 ∈ (movingBlocks S) := by
  constructor
  · intro h
    obtain ⟨q,hq,he⟩ := Finset.mem_map.mp h
    have ht := congrArg Sigma.fst (Sum.inr.inj (e.injective he))
    exact Finset.mem_image.mpr ⟨q,hq,ht⟩
  · intro h
    obtain ⟨q,hq,he⟩ := Finset.mem_image.mp h
    obtain ⟨k,u⟩ := a
    change .inr (.inr q) = k at he
    subst k
    have hU : u = 0 := Subsingleton.elim _ _
    subst u
    exact Finset.mem_map.mpr ⟨q,hq,rfl⟩

private theorem not_mem_prescribedWallMovingAxes_residual
    (e : Fin m ⊕ Sigma I ≃ Fin n) (S : Finset (Fin b)) (a : Fin m) : e (.inl a) ∉ (axes e S) := by
  intro h
  obtain ⟨q,_,he⟩ := Finset.mem_map.mp h
  exact Sum.inr_ne_inl (e.injective he)

/-- The signed root labels recover the original block linear forms. -/
theorem prescribedWallLabel_gradeForm (e : Fin m ⊕ Sigma I ≃ Fin n) (a : Ax) : (prescribedWallLabel e a).gradeForm = signedBlockGradeForm e a := by
  apply LinearMap.ext
  intro g
  rw [signedBlockGradeForm_apply]
  rcases a with a | a <;> obtain ⟨a,rfl⟩ := e.surjective a <;> rcases a with a | a <;>
    simp [prescribedWallLabel, WallGradeLabel.gradeForm, OrdinaryInduction.splitDiagonalWeights, lemma47SplitAxis]

/-- The signs on the moving blocks agree with the moving parabolic. -/
theorem prescribedWallLabel_movingGrade
    (e : Fin m ⊕ Sigma I ≃ Fin n) (S : Finset (Fin b)) (a : Ax) : (prescribedWallLabel e a).movingGrade (movingBlocks S) = w (slopes e S) a := by
  rcases a with a | a <;> obtain ⟨a,rfl⟩ := e.surjective a <;> rcases a with a | a <;>
    simp only [prescribedWallLabel, Sum.elim_inl, Sum.elim_inr, Equiv.symm_apply_apply,
      WallGradeLabel.movingGrade, OrdinaryInduction.splitDiagonalWeights, trivialLineMovingGrading,
      not_mem_prescribedWallMovingAxes_residual e S, mem_prescribedWallMovingAxes e S,
      if_false, Algebra.algebraMap_self_apply, neg_zero, neg_ite]

private theorem prescribedWallLabel_crossingForm
    (e : Fin m ⊕ Sigma I ≃ Fin n) (S : Finset (Fin b)) (a b : Ax) :
    WallGradeLabel.crossingForm (movingBlocks S) (prescribedWallLabel e a) (prescribedWallLabel e b) = complementaryWallTimeForm e S a b := by
  unfold WallGradeLabel.crossingForm complementaryWallTimeForm
  simp only [prescribedWallLabel_gradeForm, prescribedWallLabel_movingGrade]

/-- For every wall in the complementary sequence, the exact
comparisons lost in passing to the coarser parabolic are described by
one complementary root. -/
theorem exists_prescribedWallSequence_preserving_order
    (e : Fin m ⊕ Sigma I ≃ Fin n) (S : Finset (Fin b)) (hS : S.Nonempty)
    (g₀ : J → ℝ) (hg₀ : ∀ i, 0 < g₀ i) (hi₀ : Function.Injective g₀)
    (hr₀ : ∀ i j : Ax, w (slopes e S) i < w (slopes e S) j →
      w (lemma47SplitAxis I e g₀) i < w (lemma47SplitAxis I e g₀) j) :
    ∃ g : J → ℝ,
      (∀ i, 0 < g i) ∧ Function.Injective g ∧
      (∀ i j, g₀ i < g₀ j → g i < g j) ∧
      (∀ i j : Ax, w (slopes e S) i < w (slopes e S) j → w (lemma47SplitAxis I e g) i < w (lemma47SplitAxis I e g) j) ∧
      Nonempty (let x := lemma47SplitAxis I e g
        { s : ComplementaryWallSequence x (axes e S) //
          ∀ k : Fin (complementaryWallTimes x (axes e S)).card,
          ∃ r : ComplementaryRootSignature J, r.Valid (movingBlocks S) ∧ ∀ i j : Ax,
            (w (complementaryWallLine x (axes e S) (s.chamber k.succ)) i <
              w (complementaryWallLine x (axes e S) (s.chamber k.succ)) j ∧
              w (complementaryWallLine x (axes e S) (s.wall k)) i = w (complementaryWallLine x (axes e S) (s.wall k)) j) ↔
              r.Crosses (prescribedWallLabel e i) (prescribedWallLabel e j) }) := by
  classical
  obtain ⟨g,hg,hi,hord,href,hsep⟩ :=
    exists_plateauTrivialLine_separated_wallTimes_preserving_order e S g₀ hg₀ hi₀ hr₀
  let x := lemma47SplitAxis I e g
  obtain ⟨s⟩ := exists_complementaryWallSequence x (axes e S) hS.map href
  refine ⟨g,hg,hi,hord,href,⟨⟨s,?_⟩⟩⟩
  intro k
  have hm : s.wall k ∈ complementaryWallTimes x (axes e S) := by
    have hk : s.wall k ∈ Set.range s.wall := ⟨k,rfl⟩
    rw [s.wall_range] at hk
    exact hk
  obtain ⟨⟨p,q⟩,hp,hwall⟩ := Finset.mem_image.mp hm
  have hpq : w (slopes e S) p < w (slopes e S) q := (Finset.mem_filter.mp hp).2
  obtain ⟨r,hr,hpq'⟩ := exists_crossingSignature (movingBlocks S) (prescribedWallLabel e p) (prescribedWallLabel e q)
    (by simpa only [prescribedWallLabel_movingGrade] using hpq)
  have ht : complementaryWallTimeForm e S p q = r.timeForm := by
    rw [← prescribedWallLabel_crossingForm]
    exact (crossingForm_eq (movingBlocks S) hr hpq').2
  refine ⟨r,hr,?_⟩
  intro i j
  rw [s.wall_upper_comparison_lost k i j]
  constructor
  · rintro ⟨hij,hij'⟩
    have hForm := hsep i j p q hij hpq (hij'.trans hwall.symm)
    apply (crossingForm_eq_iff_crosses (movingBlocks S) hr (prescribedWallLabel e i) (prescribedWallLabel e j)
      (by simpa only [prescribedWallLabel_movingGrade] using hij)).mp
    rw [prescribedWallLabel_crossingForm, hForm, ht]
  · intro hc
    have ⟨hij,hForm⟩ := crossingForm_eq (movingBlocks S) hr hc
    rw [prescribedWallLabel_movingGrade, prescribedWallLabel_movingGrade] at hij
    rw [prescribedWallLabel_crossingForm, ← ht] at hForm
    have hTime := congrArg (fun F : Module.Dual ℝ (J → ℝ) ↦ F g) hForm
    rw [complementaryWallTimeForm_apply, complementaryWallTimeForm_apply, hwall] at hTime
    exact ⟨hij,hTime⟩

/-- A sequence with separated wall times, with no prescribed
ordering of the fixed blocks. -/
theorem exists_prescribedWallSequence
    (e : Fin m ⊕ Sigma I ≃ Fin n) (S : Finset (Fin b)) (hS : S.Nonempty) :
    ∃ g : J → ℝ,
      (∀ i, 0 < g i) ∧ Function.Injective g ∧
      (∀ i j : Ax, w (slopes e S) i < w (slopes e S) j → w (lemma47SplitAxis I e g) i < w (lemma47SplitAxis I e g) j) ∧
      Nonempty (let x := lemma47SplitAxis I e g
        { s : ComplementaryWallSequence x (axes e S) //
          ∀ k : Fin (complementaryWallTimes x (axes e S)).card,
          ∃ r : ComplementaryRootSignature J, r.Valid (movingBlocks S) ∧ ∀ i j : Ax,
            (w (complementaryWallLine x (axes e S) (s.chamber k.succ)) i <
              w (complementaryWallLine x (axes e S) (s.chamber k.succ)) j ∧
              w (complementaryWallLine x (axes e S) (s.wall k)) i = w (complementaryWallLine x (axes e S) (s.wall k)) j) ↔
              r.Crosses (prescribedWallLabel e i) (prescribedWallLabel e j) }) := by
  obtain ⟨g₀,hg₀,hi₀,hr₀⟩ := exists_plateauTrivialLine_refining_splitGrading e S
  obtain ⟨g,hg,hi,_,href,hs⟩ :=
    exists_prescribedWallSequence_preserving_order e S hS g₀ hg₀ hi₀ hr₀
  exact ⟨g,hg,hi,href,hs⟩

end ClassicalFPP.SectionFour
