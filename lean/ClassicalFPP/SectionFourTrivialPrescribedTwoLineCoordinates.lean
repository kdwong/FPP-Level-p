import ClassicalFPP.SectionFourTrivialPrescribedWallBlocks
import ClassicalFPP.SectionFourTrivialExchangeLieBlock

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

open scoped BigOperators

variable {n m R j b : ℕ}

local notation "I" => @lemma47SplitBlockAxes R j b
local notation "J" => Lemma47SplitBlock R j b
local notation "Ax" => Fin (n + 1) ⊕ Fin (n + 1)
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin (n + 1))
  (d : Lemma47SplitBlock R j b → ℝ)

/-- The unique original axis of a line block. -/
def prescribedLineAxis (p : Fin j ⊕ Fin b) : Fin (n + 1) :=
  e (.inr ⟨(Sum.inr p : Lemma47SplitBlock R j b), 0⟩)

theorem prescribedLineAxis_injective :
    Function.Injective (prescribedLineAxis (R := R) (j := j) (b := b) e) := by
  intro p q h
  exact Sum.inr.inj (congrArg Sigma.fst (Sum.inr.inj (e.injective h)))

@[simp] theorem prescribedWallLabel_positive_line (p : Fin j ⊕ Fin b) (v : Ax) :
    prescribedWallLabel e v = (.positive (.inr p) : WallGradeLabel (Lemma47SplitBlock R j b)) ↔
      v = .inl (prescribedLineAxis e p) := by
  rw [prescribedWallLabel_positive_iff e]
  constructor
  · rintro ⟨u,rfl⟩
    have hu : u = (0 : I (.inr p)) := Subsingleton.elim _ _
    subst u
    rfl
  · rintro rfl
    exact ⟨0,rfl⟩

theorem lemma47ProductBlockLabel_eq_line_iff (p : Fin j ⊕ Fin b) (u : Fin (n + 1)) :
    lemma47ProductBlockLabel (n := n) e u = some (.inr p) ↔ u = prescribedLineAxis e p := by
  have h := prescribedWallLabel_positive_line e p (.inl u)
  obtain ⟨u,rfl⟩ := e.surjective u
  rcases u with u | u <;>
    simpa [lemma47ProductBlockLabel, prescribedWallLabel] using h

@[simp] theorem prescribedWallLabel_negative_line (p : Fin j ⊕ Fin b) (v : Ax) :
    prescribedWallLabel e v = (.negative (.inr p) : WallGradeLabel (Lemma47SplitBlock R j b)) ↔
      v = .inr (prescribedLineAxis e p) := by
  rw [prescribedWallLabel_negative_iff e]
  constructor
  · rintro ⟨u,rfl⟩
    have hu : u = (0 : I (.inr p)) := Subsingleton.elim _ _
    subst u
    rfl
  · rintro rfl
    exact ⟨0,rfl⟩

@[simp] theorem prescribedLineAxis_grade (p : Fin j ⊕ Fin b) :
    lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d (prescribedLineAxis e p) =
      d (.inr p) := by
  simp [prescribedLineAxis, lemma47SplitAxis]

/-- In the two-line case the absolute block identification merges
the two line axes. The signed axes give exactly the two opposite
matrix entries of the relative nilpotent radical. -/
theorem exists_prescribedTwoLineWallCoordinates
    (p q : Fin j ⊕ Fin b) (hpq : p ≠ q) (opposite : Bool) (a y : Fin (n + 1) → ℝ)
    (hcross : ∀ u v : Ax, (w a u < w a v ∧ w y u = w y v) ↔
      (if opposite then ComplementaryRootSignature.sumFixed (.inr p : J) (.inr q)
        else .difference (.inr p) (.inr q)).Crosses (prescribedWallLabel e u) (prescribedWallLabel e v)) :
    ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K) (f : Fin 2 ⊕ K ≃ Fin (n + 1))
      (ε : Fin (n + 1) → Bool),
      let σ := exchangeSignedAxes ε
      let u := fun i : Fin 2 ↦ σ (.inl (f (.inl i)))
      f (.inl 0) = prescribedLineAxis e p ∧ f (.inl 1) = prescribedLineAxis e q ∧
      w a (u 1) < w a (u 0) ∧ w y (u 0) = w y (u 1) ∧
      w (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) (u 0) = d (.inr p) ∧
      w (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e d) (u 1) =
        (if opposite then -d (.inr q) else d (.inr q)) ∧
      ∀ v v' : Ax, (w a (σ v') < w a (σ v) ∧ w y (σ v) = w y (σ v')) ↔
        (v = .inl (f (.inl 0)) ∧ v' = .inl (f (.inl 1))) ∨
        (v = .inr (f (.inl 1)) ∧ v' = .inr (f (.inl 0))) := by
  classical
  let i := prescribedLineAxis e p
  let j := prescribedLineAxis e q
  have hij : i ≠ j := fun h ↦ hpq (prescribedLineAxis_injective e h)
  let a₂ : Fin 2 → Fin (n + 1) := ![i,j]
  have ha₂ : Function.Injective a₂ := by
    intro s t h
    fin_cases s <;> fin_cases t <;>
      first | rfl | exact (hij h).elim | exact (hij h.symm).elim
  let K := {u : Fin (n + 1) // u ∉ Set.range a₂}
  let f : Fin 2 ⊕ K ≃ Fin (n + 1) :=
    (Equiv.sumCongr (Equiv.ofInjective a₂ ha₂) (Equiv.refl K)).trans
      (Equiv.Set.sumCompl (Set.range a₂))
  let ε : Fin (n + 1) → Bool := fun u ↦ opposite && decide (u = j)
  let σ := exchangeSignedAxes ε
  have hfi : f (.inl 0) = i := rfl
  have hfj : f (.inl 1) = j := rfl
  have hεi : ε i = false := by simp [ε,hij]
  have hεj : ε j = opposite := by simp [ε]
  have hσi : σ (.inl i) = .inl i := by simp [σ,exchangeSignedAxes,hεi]
  have hσi' : σ (.inr i) = .inr i := by simp [σ,exchangeSignedAxes,hεi]
  have hσj : σ (.inl j) = if opposite then .inr j else .inl j := by
    simp [σ,exchangeSignedAxes,hεj]
  have hσj' : σ (.inr j) = if opposite then .inl j else .inr j := by
    simp [σ,exchangeSignedAxes,hεj]
  have pull {u u' : Ax} (hu : σ u = u') (v : Ax) : σ v = u' ↔ v = u :=
    ⟨fun h ↦ σ.injective (h.trans hu.symm), fun h ↦ (congrArg σ h).trans hu⟩
  have hrev (v v' : Ax) :
      (w a (σ v') < w a (σ v) ∧ w y (σ v) = w y (σ v')) ↔
        (v = .inl i ∧ v' = .inl j) ∨ (v = .inr j ∧ v' = .inr i) := by
    rw [eq_comm (a := w y (σ v)), hcross]
    have hi : σ (.inl i) = .inl (prescribedLineAxis e p) := hσi
    have hi' : σ (.inr i) = .inr (prescribedLineAxis e p) := hσi'
    cases opposite with
    | false =>
      have hj : σ (.inl j) = .inl (prescribedLineAxis e q) := by simpa using hσj
      have hj' : σ (.inr j) = .inr (prescribedLineAxis e q) := by simpa using hσj'
      simp only [Bool.false_eq_true, if_false, ComplementaryRootSignature.Crosses,
        prescribedWallLabel_positive_line, prescribedWallLabel_negative_line,
        pull hi, pull hi', pull hj, pull hj'] <;> tauto
    | true =>
      have hj : σ (.inl j) = .inr (prescribedLineAxis e q) := by simpa using hσj
      have hj' : σ (.inr j) = .inl (prescribedLineAxis e q) := by simpa using hσj'
      simp only [if_true, ComplementaryRootSignature.Crosses,
        prescribedWallLabel_positive_line, prescribedWallLabel_negative_line,
        pull hi, pull hi', pull hj, pull hj'] <;> tauto
  obtain ⟨hlt, heq⟩ := (hrev (.inl i) (.inl j)).2 (.inl ⟨rfl,rfl⟩)
  refine ⟨K, inferInstance, inferInstance, f, ε, hfi, hfj, hlt, heq, ?_, ?_, fun v v' ↦ hrev v v'⟩
  · change w (lemma47SplitAxis (@lemma47SplitBlockAxes R _ b) e d) (σ (.inl (f (.inl 0)))) = _
    rw [hfi, hσi]
    exact prescribedLineAxis_grade e d p
  · change w (lemma47SplitAxis (@lemma47SplitBlockAxes R _ b) e d) (σ (.inl (f (.inl 1)))) = _
    rw [hfj, hσj]
    cases opposite <;> simp [OrdinaryInduction.splitDiagonalWeights, j]

/-- The parity of a pair consisting of a moving trivial line and one
other line is one for an original sign line and zero for another
original trivial line. -/
def prescribedTwoLineParity (q : Fin j ⊕ Fin b) : ℤ :=
  Sum.elim (fun _ ↦ 1) (fun _ ↦ 0) q

theorem prescribedTwoLineParity_zero_or_one (q : Fin j ⊕ Fin b) :
    prescribedTwoLineParity q = 0 ∨ prescribedTwoLineParity q = 1 := by
  cases q <;> simp [prescribedTwoLineParity]

private abbrev twoLineBlockMap (p : Fin b) (q : Fin j ⊕ Fin b)
    (hpq : (.inr (.inr p) : Lemma47SplitBlock R j b) ≠ .inr q)
    : Option (Lemma47SplitBlock R j b) → Option {u : Lemma47SplitBlock R j b // u ≠ .inr q} :=
  ComplementaryRootSignature.exchangeBlockMap
    (.inr (.inr p) : Lemma47SplitBlock R j b) (.inr q) hpq

private abbrev twoLineActiveBlock (p : Fin b) (q : Fin j ⊕ Fin b)
    (hpq : (.inr (.inr p) : Lemma47SplitBlock R j b) ≠ .inr q)
    : Option {u : Lemma47SplitBlock R j b // u ≠ .inr q} :=
  some ⟨.inr (.inr p), hpq⟩

section Row

variable (p : Fin b) (q : Fin j ⊕ Fin b)
    (hpq : (.inr (.inr p) : Lemma47SplitBlock R j b) ≠ .inr q)

include hpq in
/-- The compact block associated with this exchange has the two
specified original line axes. -/
theorem prescribedTwoLineWall_active_iff (v : Fin (n + 1)) :
    twoLineBlockMap p q hpq (lemma47ProductBlockLabel e v) = twoLineActiveBlock p q hpq ↔
      v = prescribedLineAxis e (.inr p) ∨ v = prescribedLineAxis e q := by
  have h (t : Option (Lemma47SplitBlock R j b)) :
      twoLineBlockMap p q hpq t = twoLineActiveBlock p q hpq ↔
        t = some (.inr (.inr p)) ∨ t = some (.inr q) := by
    cases t with
    | none => simp [twoLineBlockMap, twoLineActiveBlock, ComplementaryRootSignature.exchangeBlockMap]
    | some l =>
      change splitExchangeWallLabels (.inr (.inr p) : Lemma47SplitBlock R j b)
        (.inr q) hpq l = some ⟨.inr (.inr p), hpq⟩ ↔ _
      rw [splitExchangeWallLabels_eq_active]
      simp
  rw [h, lemma47ProductBlockLabel_eq_line_iff, lemma47ProductBlockLabel_eq_line_iff]

include hpq in
theorem prescribedTwoLineWall_off_active {v «w» : Option (Lemma47SplitBlock R j b)}
    (hv : twoLineBlockMap p q hpq v ≠ twoLineActiveBlock p q hpq)
    (h : twoLineBlockMap p q hpq v = twoLineBlockMap p q hpq «w») :
    v = «w» :=
  ComplementaryRootSignature.exchangeBlockMap_off_active
    (.inr (.inr p) : Lemma47SplitBlock R j b) (.inr q) hpq hv h

include hpq in
theorem prescribedTwoLineWall_original_trace (A : ℤ) (k : Fin R → ℕ) :
    (∑ v, if twoLineBlockMap p q hpq (lemma47ProductBlockLabel e v) = twoLineActiveBlock p q hpq then
      (EnlargedCompactWeight.original (j := j) (b := b) (m := m) A k).row
        ((lemma47ProductAxes.trans e).symm v) else 0) = 2 * A - 2 + prescribedTwoLineParity q := by
  classical
  have hne : prescribedLineAxis e (.inr p) ≠ prescribedLineAxis e q :=
    fun he ↦ hpq (congrArg Sum.inr (prescribedLineAxis_injective e he))
  have hfilter : Finset.univ.filter (fun v ↦
    twoLineBlockMap p q hpq (lemma47ProductBlockLabel e v) = twoLineActiveBlock p q hpq) =
      {prescribedLineAxis e (.inr p), prescribedLineAxis e q} := by
    ext v
    simp [prescribedTwoLineWall_active_iff e p q hpq]
  rw [← Finset.sum_filter, hfilter, Finset.sum_insert (by simpa using hne), Finset.sum_singleton]
  have hcoord (line : Fin j ⊕ Fin b) :
      (lemma47ProductAxes.trans e).symm (prescribedLineAxis e line) = .inr (.inl line) := by
    apply (lemma47ProductAxes.trans e).injective
    rw [Equiv.apply_symm_apply]
    cases line <;> rfl
  rw [hcoord (.inr p), hcoord q]
  cases q <;> simp [prescribedTwoLineParity, EnlargedCompactWeight.original,
    EnlargedCompactWeight.row] <;> ring

include hpq in
/-- Either order of the two axes in the matrix calculation agrees
with the order used for the compact highest weight up to reversal. -/
theorem prescribedTwoLineWall_order_cases
    (g : Fin 2 ≃ {v : Fin (n + 1) //
      twoLineBlockMap p q hpq (lemma47ProductBlockLabel e v) = twoLineActiveBlock p q hpq}) :
    ((g 0).val = prescribedLineAxis e (.inr p) ∧ (g 1).val = prescribedLineAxis e q) ∨
      ((g 0).val = prescribedLineAxis e q ∧ (g 1).val = prescribedLineAxis e (.inr p)) := by
  have hd : (g 0).val ≠ (g 1).val := fun h ↦ (by decide : (0 : Fin 2) ≠ 1)
    (g.injective (Subtype.ext h))
  rcases (prescribedTwoLineWall_active_iff e p q hpq _).1 (g 0).property with h₀ | h₀ <;>
    rcases (prescribedTwoLineWall_active_iff e p q hpq _).1 (g 1).property with h₁ | h₁
  · exact (hd (h₀.trans h₁.symm)).elim
  · exact .inl ⟨h₀,h₁⟩
  · exact .inr ⟨h₀,h₁⟩
  · exact (hd (h₀.trans h₁.symm)).elim

end Row

end ClassicalFPP.SectionFour
