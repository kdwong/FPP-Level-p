import ClassicalFPP.SectionFourTrivialGenericWallGrading

/-! The restricted roots crossed on the complementary segment. -/

noncomputable section

set_option autoImplicit false

namespace ClassicalFPP.SectionFour

/-- A signed eigenspace of the fine grading. Zero is the residual
symplectic eigenspace. -/
inductive WallGradeLabel (J : Type*) where
  | zero
  | positive (j : J)
  | negative (j : J)
  deriving DecidableEq

namespace WallGradeLabel

variable {J : Type*}

/-- The fine signed grade as a linear form. -/
def gradeForm : WallGradeLabel J → Module.Dual ℝ (J → ℝ)
  | .zero => 0
  | .positive j => LinearMap.proj (R := ℝ) (φ := fun _ : J ↦ ℝ) j
  | .negative j => -LinearMap.proj (R := ℝ) (φ := fun _ : J ↦ ℝ) j

/-- The signed grade of the moving flag. -/
def movingGrade (S : Finset J) [DecidableEq J] : WallGradeLabel J → ℝ
  | .zero => 0
  | .positive j => if j ∈ S then 1 else 0
  | .negative j => if j ∈ S then -1 else 0

variable [DecidableEq J] (S : Finset J)

theorem movingGrade_cases (a : WallGradeLabel J) :
    movingGrade S a = -1 ∨ movingGrade S a = 0 ∨ movingGrade S a = 1 := by
  cases a with
  | zero => simp [movingGrade]
  | positive p => by_cases hp : p ∈ S <;> simp [movingGrade, hp]
  | negative p => by_cases hp : p ∈ S <;> simp [movingGrade, hp]

theorem movingGrade_eq_one (a : WallGradeLabel J) :
    movingGrade S a = 1 ↔ ∃ j ∈ S, a = .positive j := by
  cases a with
  | zero => simp [movingGrade]
  | positive p => by_cases hp : p ∈ S <;> simp [movingGrade, hp]
  | negative p => by_cases hp : p ∈ S <;> simp [movingGrade, hp] <;> norm_num

theorem movingGrade_eq_neg_one (a : WallGradeLabel J) :
    movingGrade S a = -1 ↔ ∃ j ∈ S, a = .negative j := by
  cases a with
  | zero => simp [movingGrade]
  | positive p => by_cases hp : p ∈ S <;> simp [movingGrade, hp] <;> norm_num
  | negative p => by_cases hp : p ∈ S <;> simp [movingGrade, hp]

theorem movingGrade_eq_zero (a : WallGradeLabel J) :
    movingGrade S a = 0 ↔ a = .zero ∨
      (∃ j ∉ S, a = .positive j) ∨ (∃ j ∉ S, a = .negative j) := by
  cases a with
  | zero => simp [movingGrade]
  | positive p => by_cases hp : p ∈ S <;> simp [movingGrade, hp]
  | negative p => by_cases hp : p ∈ S <;> simp [movingGrade, hp]

/-- For a pair of distinct moving grades, the crossing time is given
by the increment of the fine grading divided by the increment of the
moving grading. -/
def crossingForm (a b : WallGradeLabel J) : Module.Dual ℝ (J → ℝ) :=
  (movingGrade S b - movingGrade S a)⁻¹ • (gradeForm b - gradeForm a)

end WallGradeLabel

/-- The four forms of complementary walls. The fixed factor in the
second and third cases may be a plane or a parity line. -/
inductive ComplementaryRootSignature (J : Type*) where
  | end (moving : J)
  | difference (moving fixed : J)
  | sumFixed (moving fixed : J)
  | sumMoving (first second : J)
  deriving DecidableEq

namespace ComplementaryRootSignature

open WallGradeLabel

variable {J : Type*} [DecidableEq J]

/-- The support conditions imposed by the moving flag. -/
def Valid (S : Finset J) : ComplementaryRootSignature J → Prop
  | .end p => p ∈ S
  | .difference p q | .sumFixed p q => p ∈ S ∧ q ∉ S
  | .sumMoving p q => p ∈ S ∧ q ∈ S ∧ p ≠ q

/-- The pairs whose order reverses at the indicated wall. The zero
and opposite-axis comparisons in the end case share one wall. -/
def Crosses : ComplementaryRootSignature J → WallGradeLabel J → WallGradeLabel J → Prop
  | .end p, a, b =>
      (a = .negative p ∧ b = .zero) ∨ (a = .zero ∧ b = .positive p) ∨
        (a = .negative p ∧ b = .positive p)
  | .difference p q, a, b =>
      (a = .negative p ∧ b = .negative q) ∨ (a = .positive q ∧ b = .positive p)
  | .sumFixed p q, a, b =>
      (a = .negative p ∧ b = .positive q) ∨ (a = .negative q ∧ b = .positive p)
  | .sumMoving p q, a, b =>
      (a = .negative p ∧ b = .positive q) ∨ (a = .negative q ∧ b = .positive p)

/-- The root form normalized by its positive value on the moving grading. -/
def timeForm : ComplementaryRootSignature J → Module.Dual ℝ (J → ℝ)
  | .end p => gradeForm (.positive p)
  | .difference p q => gradeForm (.positive p) - gradeForm (.positive q)
  | .sumFixed p q => gradeForm (.positive p) + gradeForm (.positive q)
  | .sumMoving p q => (1 / 2 : ℝ) • (gradeForm (.positive p) + gradeForm (.positive q))

variable (S : Finset J)

/-- The stipulated comparisons have the stipulated crossing form. -/
theorem crossingForm_eq {r : ComplementaryRootSignature J} (hr : r.Valid S)
    {a b : WallGradeLabel J} (h : r.Crosses a b) :
    movingGrade S a < movingGrade S b ∧ crossingForm S a b = r.timeForm := by
  cases r with
  | «end» p =>
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      simp [movingGrade, crossingForm, gradeForm, timeForm, Valid] at hr ⊢ <;>
      simp [hr] <;> module
  | difference p q =>
    obtain ⟨hp,hq⟩ := hr
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      simp [movingGrade, crossingForm, gradeForm, timeForm, hp,hq] <;> module
  | sumFixed p q =>
    obtain ⟨hp,hq⟩ := hr
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      simp [movingGrade, crossingForm, gradeForm, timeForm, hp,hq, add_comm] <;> module
  | sumMoving p q =>
    obtain ⟨hp,hq,_⟩ := hr
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      simp [movingGrade, crossingForm, gradeForm, timeForm, hp,hq, add_comm] <;> module

/-- Every pair of distinct moving grades has exactly one of the four
forms of comparison. -/
theorem exists_crossingSignature (a b : WallGradeLabel J) (h : movingGrade S a < movingGrade S b) :
    ∃ r : ComplementaryRootSignature J, r.Valid S ∧ r.Crosses a b := by
  have hs : (movingGrade S a = -1 ∧ movingGrade S b = 0) ∨
      (movingGrade S a = 0 ∧ movingGrade S b = 1) ∨
      (movingGrade S a = -1 ∧ movingGrade S b = 1) := by
    rcases movingGrade_cases S a with ha | ha | ha <;>
      rcases movingGrade_cases S b with hb | hb | hb <;>
      first | exact Or.inl ⟨ha,hb⟩ | exact Or.inr (Or.inl ⟨ha,hb⟩) |
        exact Or.inr (Or.inr ⟨ha,hb⟩) | exfalso; linarith
  rcases hs with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩
  · obtain ⟨p,hp,rfl⟩ := (movingGrade_eq_neg_one S a).mp ha
    rcases (movingGrade_eq_zero S b).mp hb with rfl | ⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩
    · exact ⟨.end p,hp,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨.sumFixed p q,⟨hp,hq⟩,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨.difference p q,⟨hp,hq⟩,Or.inl ⟨rfl,rfl⟩⟩
  · obtain ⟨p,hp,rfl⟩ := (movingGrade_eq_one S b).mp hb
    rcases (movingGrade_eq_zero S a).mp ha with rfl | ⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩
    · exact ⟨.end p,hp,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    · exact ⟨.difference p q,⟨hp,hq⟩,Or.inr ⟨rfl,rfl⟩⟩
    · exact ⟨.sumFixed p q,⟨hp,hq⟩,Or.inr ⟨rfl,rfl⟩⟩
  · obtain ⟨p,hp,rfl⟩ := (movingGrade_eq_neg_one S a).mp ha
    obtain ⟨q,hq,rfl⟩ := (movingGrade_eq_one S b).mp hb
    by_cases h : p = q
    · subst q
      exact ⟨.end p,hp,Or.inr (Or.inr ⟨rfl,rfl⟩)⟩
    · exact ⟨.sumMoving p q,⟨hp,hq,h⟩,Or.inl ⟨rfl,rfl⟩⟩

/-- The moving indices supporting the normalized form. -/
def movingBlocks : ComplementaryRootSignature J → Finset J
  | .end p | .difference p _ | .sumFixed p _ => {p}
  | .sumMoving p q => {p,q}

/-- The fixed index, with its coefficient sign. -/
def fixedBlock : ComplementaryRootSignature J → Option (J × Bool)
  | .difference _ q => some (q,false)
  | .sumFixed _ q => some (q,true)
  | _ => none

private theorem movingBlocks_subset {r : ComplementaryRootSignature J} (hr : r.Valid S) :
    r.movingBlocks ⊆ S := by
  cases r <;> simp_all [Valid, movingBlocks, Finset.insert_subset_iff]

private theorem fixedBlock_not_mem {r : ComplementaryRootSignature J} (hr : r.Valid S) {q : J} {b : Bool}
    (h : r.fixedBlock = some (q,b)) : q ∉ S := by
  cases r <;> simp_all [fixedBlock, Valid]

private theorem movingBlocks_iff_eval_ne_zero {r : ComplementaryRootSignature J} (hr : r.Valid S)
    {j : J} (hj : j ∈ S) : j ∈ r.movingBlocks ↔ r.timeForm (Pi.single j 1) ≠ 0 := by
  classical
  cases r with
  | «end» p =>
    by_cases h : j = p <;> simp [movingBlocks, timeForm, gradeForm, Pi.single_apply, eq_comm, h]
  | difference p q =>
    have hq : j ≠ q := fun h ↦ hr.2 (h ▸ hj)
    have hpq : p ≠ q := fun h ↦ hr.2 (h ▸ hr.1)
    by_cases hp : j = p <;>
      simp [movingBlocks, timeForm, gradeForm, Pi.single_apply, hp, hq,
        Ne.symm hq, Ne.symm hpq, hpq, eq_comm]
  | sumFixed p q =>
    have hq : j ≠ q := fun h ↦ hr.2 (h ▸ hj)
    have hpq : p ≠ q := fun h ↦ hr.2 (h ▸ hr.1)
    by_cases hp : j = p <;>
      simp [movingBlocks, timeForm, gradeForm, Pi.single_apply, hp, hq,
        Ne.symm hq, Ne.symm hpq, hpq, eq_comm]
  | sumMoving p q =>
    have hpq : p ≠ q := hr.2.2
    by_cases hp : j = p
    · subst j
      norm_num [movingBlocks, timeForm, gradeForm, Pi.single_apply, hpq, Ne.symm hpq]
    · by_cases hq : j = q
      · subst j
        norm_num [movingBlocks, timeForm, gradeForm, Pi.single_apply, hpq, Ne.symm hpq]
      · norm_num [movingBlocks, timeForm, gradeForm, Pi.single_apply, hp, hq, Ne.symm hp, Ne.symm hq]
private theorem fixedBlock_eval {r : ComplementaryRootSignature J} (hr : r.Valid S)
    {j : J} (hj : j ∉ S) : r.timeForm (Pi.single j 1) =
      if r.fixedBlock = some (j,true) then 1 else if r.fixedBlock = some (j,false) then -1 else 0 := by
  classical
  cases r with
  | «end» p =>
    have hp : j ≠ p := fun h ↦ hj (h.symm ▸ hr)
    simp [timeForm, gradeForm, fixedBlock, Pi.single_apply, hp, Ne.symm hp]
  | difference p q =>
    have hp : j ≠ p := fun h ↦ hj (h.symm ▸ hr.1)
    have hpq : p ≠ q := fun h ↦ hr.2 (h ▸ hr.1)
    by_cases hq : j = q <;>
      simp [timeForm, gradeForm, fixedBlock, Pi.single_apply, eq_comm, hp, hq, hpq, Ne.symm hpq]
  | sumFixed p q =>
    have hp : j ≠ p := fun h ↦ hj (h.symm ▸ hr.1)
    have hpq : p ≠ q := fun h ↦ hr.2 (h ▸ hr.1)
    by_cases hq : j = q <;>
      simp [timeForm, gradeForm, fixedBlock, Pi.single_apply, eq_comm, hp, hq, hpq, Ne.symm hpq]
  | sumMoving p q =>
    have hp : j ≠ p := fun h ↦ hj (h.symm ▸ hr.1)
    have hq : j ≠ q := fun h ↦ hj (h.symm ▸ hr.2.1)
    simp [timeForm, gradeForm, fixedBlock, Pi.single_apply, hp,hq,Ne.symm hp,Ne.symm hq]

private theorem same_signature_from_support {r t : ComplementaryRootSignature J}
    (hr : r.Valid S) (ht : t.Valid S) (hm : r.movingBlocks = t.movingBlocks)
    (hf : r.fixedBlock = t.fixedBlock) : ∀ a b, r.Crosses a b ↔ t.Crosses a b := by
  classical
  intro a b
  cases r <;> cases t <;> simp [fixedBlock] at hf
  · simp only [movingBlocks, Finset.singleton_inj] at hm
    subst_vars
    rfl
  · have h := congrArg Finset.card hm
    simp [movingBlocks, ht.2.2] at h
  · simp only [movingBlocks, Finset.singleton_inj] at hm
    subst_vars
    rfl
  · simp only [movingBlocks, Finset.singleton_inj] at hm
    subst_vars
    rfl
  · have h := congrArg Finset.card hm
    simp [movingBlocks, hr.2.2] at h
  · rename_i p q u v
    change ({p,q} : Finset J) = {u,v} at hm
    have hp : p = u ∨ p = v := by
      have h : p ∈ ({u,v} : Finset J) := hm ▸ (by simp : p ∈ ({p,q} : Finset J))
      simpa only [Finset.mem_insert, Finset.mem_singleton] using h
    have hq : q = u ∨ q = v := by
      have h : q ∈ ({u,v} : Finset J) := hm ▸ (by simp : q ∈ ({p,q} : Finset J))
      simpa only [Finset.mem_insert, Finset.mem_singleton] using h
    rcases hp with hp | hp <;> rcases hq with hq | hq
    · exact (hr.2.2 (hp.trans hq.symm)).elim
    · subst_vars
      rfl
    · subst_vars
      simp [Crosses, or_comm]
    · exact (hr.2.2 (hp.trans hq.symm)).elim

/-- Equality of two normalized root forms identifies exactly the same
wall comparisons, including the two orders of a moving pair. -/
theorem crosses_iff_of_timeForm_eq {r t : ComplementaryRootSignature J}
    (hr : r.Valid S) (ht : t.Valid S) (h : r.timeForm = t.timeForm) :
    ∀ a b, r.Crosses a b ↔ t.Crosses a b := by
  classical
  have hm : r.movingBlocks = t.movingBlocks := by
    ext j
    by_cases hj : j ∈ S
    · rw [movingBlocks_iff_eval_ne_zero S hr hj, movingBlocks_iff_eval_ne_zero S ht hj, h]
    · exact iff_of_false (fun hj' ↦ hj (movingBlocks_subset S hr hj'))
        (fun hj' ↦ hj (movingBlocks_subset S ht hj'))
  have hs {r t : ComplementaryRootSignature J}
      (hr : r.Valid S) (ht : t.Valid S) (h : r.timeForm = t.timeForm)
      (j : J) (b : Bool) (hf : r.fixedBlock = some (j,b)) : t.fixedBlock = some (j,b) := by
    have hj := fixedBlock_not_mem S hr hf
    have he := congrArg (fun f : Module.Dual ℝ (J → ℝ) ↦ f (Pi.single j 1)) h
    rw [fixedBlock_eval S hr hj, fixedBlock_eval S ht hj, hf] at he
    cases b with
    | false =>
      by_contra hfalse
      by_cases htrue : t.fixedBlock = some (j, true) <;>
        norm_num [hfalse, htrue] at he
    | true =>
      by_contra htrue
      by_cases hfalse : t.fixedBlock = some (j, false) <;>
        norm_num [hfalse, htrue] at he
  have hf : r.fixedBlock = t.fixedBlock := by
    cases hrf : r.fixedBlock with
    | some j =>
      obtain ⟨j,b⟩ := j
      exact (hs hr ht h j b hrf).symm
    | none =>
      cases htf : t.fixedBlock with
      | none => rfl
      | some j =>
        obtain ⟨j,b⟩ := j
        have he := hs ht hr h.symm j b htf
        rw [hrf] at he
        contradiction
  exact same_signature_from_support S hr ht hm hf

/-- A pair of distinct moving grades shares a normalized form with a
given restricted root precisely when it crosses that root's wall. -/
theorem crossingForm_eq_iff_crosses {r : ComplementaryRootSignature J} (hr : r.Valid S)
    (a b : WallGradeLabel J) (h : movingGrade S a < movingGrade S b) :
    crossingForm S a b = r.timeForm ↔ r.Crosses a b := by
  constructor
  · intro he
    obtain ⟨t,ht,hc⟩ := exists_crossingSignature S a b h
    exact (crosses_iff_of_timeForm_eq S ht hr ((crossingForm_eq S ht hc).2.symm.trans he) a b).mp hc
  · intro hc
    exact (crossingForm_eq S hr hc).2
end ComplementaryRootSignature
end ClassicalFPP.SectionFour
