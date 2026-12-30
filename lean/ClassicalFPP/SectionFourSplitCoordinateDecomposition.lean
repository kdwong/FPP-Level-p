import SharedGK.Modules.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Set.Finite.Range
import Mathlib.Logic.Equiv.Sum
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Linarith

/-! Finite coordinate decompositions by equal nonnegative split values. -/

noncomputable section

set_option autoImplicit false

namespace ClassicalFPP.SectionFour.SplitCoordinateDecomposition

/-- The labels of blocks of size two and of the two classes of lines. -/
abbrev Block (R j b : ℕ) := Fin R ⊕ (Fin j ⊕ Fin b)

/-- The coordinate set of a two-dimensional block or a line. -/
abbrev Axes {R j b : ℕ} : Block R j b → Type
  | .inl _ => Fin 2
  | .inr _ => Fin 1

instance {R j b : ℕ} (a : Block R j b) : Fintype (Axes a) :=
  match a with
  | .inl _ => inferInstanceAs (Fintype (Fin 2))
  | .inr _ => inferInstanceAs (Fintype (Fin 1))

instance {R j b : ℕ} (a : Block R j b) : DecidableEq (Axes a) :=
  match a with
  | .inl _ => inferInstanceAs (DecidableEq (Fin 2))
  | .inr _ => inferInstanceAs (DecidableEq (Fin 1))

/-- The tuple that is zero on the residual coordinates and constant on each block. -/
def axis {n : ℕ} {Z J : Type} (I : J → Type)
    (e : Z ⊕ Sigma I ≃ Fin n) (d : J → ℝ) : Fin n → ℝ :=
  (Sum.elim (fun _ : Z ↦ (0 : ℝ)) (fun i : Sigma I ↦ d i.1)).comp e.symm

variable {n : ℕ}

/-- A nonnegative split diagonal in its original residual and
positive-grade block coordinates, with no bound on block dimensions. -/
theorem exists_nonnegativeSplitBlockCoordinates (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) :
    let Z := {i : Fin n // x i = 0}
    let N := {i : Fin n // x i ≠ 0}
    let J := Set.range (fun i : N ↦ x i.val)
    let g (i : N) : J := ⟨x i.val, i, rfl⟩
    let F (a : J) := {i : N // g i = a}
    ∃ e : Z ⊕ Sigma F ≃ Fin n,
      axis F e Subtype.val = x ∧ ∀ a : J, 0 < a.val := by
  classical
  intro Z N J g F
  let e : Z ⊕ Sigma F ≃ Fin n :=
    ((Equiv.refl Z).sumCongr (Equiv.sigmaFiberEquiv g)).trans
      (Equiv.sumCompl (fun i : Fin n ↦ x i = 0))
  refine ⟨e, ?_, ?_⟩
  · funext i
    obtain ⟨u, rfl⟩ := e.surjective i
    unfold axis
    rw [Function.comp_apply, e.symm_apply_apply]
    rcases u with a | ⟨a, v⟩
    · exact a.property.symm
    · exact (congrArg Subtype.val v.property).symm
  · intro a
    obtain ⟨i, hi⟩ := a.property
    exact hi ▸ lt_of_le_of_ne (hx i.val) (Ne.symm i.property)

/-- A nonnegative split diagonal with positive blocks of size at most
two has the existing product description by residual, plane, and line
compact factors. The number of zero coordinates is arbitrary. -/
theorem exists_smallSplitBlockCoordinates
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hsmall : ∀ t > 0, Nat.card {i : Fin n // x i = t} ≤ 2) :
    ∃ (m R j : ℕ) (e : Fin m ⊕ Sigma (@Axes R j 0) ≃ Fin n)
      (d : Block R j 0 → ℝ),
      (∀ a, 0 < d a) ∧ Function.Injective d ∧ axis _ e d = x := by
  classical
  let Z := {i : Fin n // x i = 0}
  let N := {i : Fin n // x i ≠ 0}
  let J := Set.range (fun i : N ↦ x i.val)
  let g (i : N) : J := ⟨x i.val, i, rfl⟩
  let : Finite J := (Set.finite_range (fun i : N ↦ x i.val)).to_subtype
  let : Fintype J := Fintype.ofFinite J
  let F (a : J) := {i : N // g i = a}
  have hpos (a : J) : 0 < a.val := by
    obtain ⟨i, hi⟩ := a.property
    exact hi ▸ lt_of_le_of_ne (hx i.val) (Ne.symm i.property)
  have hcard (a : J) : 0 < Fintype.card (F a) ∧ Fintype.card (F a) ≤ 2 := by
    constructor
    · obtain ⟨i, hi⟩ := a.property
      let : Nonempty (F a) := ⟨⟨i, Subtype.ext hi⟩⟩
      exact Fintype.card_pos
    · let f (i : F a) : {i : Fin n // x i = a.val} :=
        ⟨i.val.val, congrArg Subtype.val i.property⟩
      have hf : Function.Injective f := by
        intro i k hik
        apply Subtype.ext
        apply Subtype.ext
        exact congrArg (fun v : {i : Fin n // x i = a.val} ↦ v.val) hik
      exact (Fintype.card_le_of_injective f hf).trans
        (by simpa only [Nat.card_eq_fintype_card] using hsmall a.val (hpos a))
  let U := {a : J // Fintype.card (F a) = 2}
  let V := {a : J // Fintype.card (F a) ≠ 2}
  let R := Fintype.card U
  let j := Fintype.card V
  let m := Fintype.card Z
  let b : Block R j 0 ≃ J :=
    ((Equiv.refl (Fin R)).sumCongr (Equiv.sumEmpty (Fin j) (Fin 0))).trans
      (((Fintype.equivFin U).symm.sumCongr (Fintype.equivFin V).symm).trans
        (Equiv.sumCompl (fun a : J ↦ Fintype.card (F a) = 2)))
  let I := @Axes R j 0
  have hsize (a : Block R j 0) : Fintype.card (I a) = Fintype.card (F (b a)) := by
    rcases a with a | (a | a)
    · exact (Fintype.card_fin 2).trans ((Fintype.equivFin U).symm a).property.symm
    · have hn : Fintype.card (F (b (.inr (.inl a)))) ≠ 2 := ((Fintype.equivFin V).symm a).property
      have h := hcard (b (.inr (.inl a)))
      rw [Fintype.card_fin]
      omega
    · exact Fin.elim0 a
  let f (a : Block R j 0) : I a ≃ F (b a) := Fintype.equivOfCardEq (hsize a)
  let e : Fin m ⊕ Sigma I ≃ Fin n :=
    ((Fintype.equivFin Z).symm.sumCongr ((Equiv.sigmaCongr b f).trans (Equiv.sigmaFiberEquiv g))).trans
      (Equiv.sumCompl (fun i : Fin n ↦ x i = 0))
  let d (a : Block R j 0) : ℝ := (b a).val
  have hd : Function.Injective d := fun _ _ h ↦ b.injective (Subtype.ext h)
  have he : axis I e d = x := by
    funext i
    obtain ⟨u, rfl⟩ := e.surjective i
    unfold axis
    rw [Function.comp_apply, e.symm_apply_apply]
    rcases u with u | ⟨a, v⟩
    · exact ((Fintype.equivFin Z).symm u).property.symm
    · exact (congrArg Subtype.val (f a v).property).symm
  exact ⟨m, R, j, e, d, fun a ↦ hpos (b a), hd, he⟩

/-- A signed nonzero eigenspace has one axis for each ordinary axis
with the corresponding absolute grade. -/
def signedFibreAbsEquiv (c : Fin n → ℝ) {t : ℝ} (ht : t ≠ 0) :
    {p : Fin n ⊕ Fin n // Sum.elim c (fun i ↦ -c i) p = t} ≃ {i : Fin n // |c i| = |t|} := by
  classical
  let f (p : {p : Fin n ⊕ Fin n // Sum.elim c (fun i ↦ -c i) p = t}) : {i : Fin n // |c i| = |t|} := by
    refine ⟨Sum.elim id id p.val, ?_⟩
    rcases p with ⟨p | p, hp⟩
    · change |c p| = |t|
      exact congrArg abs hp
    · change |c p| = |t|
      have hp' : -c p = t := hp
      exact (abs_neg (c p)).symm.trans (congrArg abs hp')
  let g (a : {i : Fin n // |c i| = |t|}) : {p : Fin n ⊕ Fin n // Sum.elim c (fun i ↦ -c i) p = t} :=
    if h : c a.val = t then ⟨.inl a.val, h⟩
    else ⟨.inr a.val, by
      change -c a.val = t
      have h' := (abs_eq_abs.mp a.property).resolve_left h
      linarith⟩
  refine ⟨f, g, ?_, ?_⟩
  · rintro ⟨p | p, hp⟩
    · have hp' : c p = t := hp
      apply Subtype.ext
      simp [g, f, hp']
    · have hp' : -c p = t := hp
      have hn : c p ≠ t := by
        intro he
        exact ht (by linarith only [hp', he])
      apply Subtype.ext
      simp [g, f, hn]
  · intro a
    apply Subtype.ext
    dsimp only [g]
    split <;> rfl

end ClassicalFPP.SectionFour.SplitCoordinateDecomposition
