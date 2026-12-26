import ClassicalFPP.SectionFourSplitFlagLeviCoinduction
import ClassicalFPP.SectionFourTwoLineWallDiagonal
import ClassicalFPP.SectionFourSplitFlagHaar
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticMatrixRootVectors
import Mathlib.Tactic.NoncommRing

/-! Haar normalization for the standard operator exchanging two adjacent
singleton grades in the original real symplectic group. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

section Trace

variable {g h : Type*} [LieRing g] [LieAlgebra ℝ g] [LieRing h] [LieAlgebra ℝ h]
  [FiniteDimensional ℝ g] [FiniteDimensional ℝ h]

/-- Suppose a subalgebra is the kernel of one linear coordinate. If the
image of an element is a bracket in the larger algebra and its adjoint
action on that coordinate has eigenvalue `a`, its adjoint trace on the
subalgebra is `-a`. -/
private theorem trace_ad_eq_neg_of_one_coordinate
    (i : h →ₗ⁅ℝ⁆ g) (hi : Function.Injective i)
    (u : h) (q : g →ₗ[ℝ] ℝ) (s : g) (hs : q s = 1)
    (hker : ∀ x : g, q x = 0 ↔ x ∈ LinearMap.range i.toLinearMap)
    (a : ℝ) (ha : ∀ x, q ⁅i u, x⁆ = a * q x)
    (hbr : ∃ e f : g, i u = ⁅e, f⁆) :
    LinearMap.trace ℝ h (LieAlgebra.ad ℝ h u) = -a := by
  let D := LieAlgebra.ad ℝ g (i u)
  let A := LieAlgebra.ad ℝ h u
  let L : ℝ →ₗ[ℝ] g := (1 : ℝ →ₗ[ℝ] ℝ).smulRight s
  have hL (r : ℝ) : q (L r) = r := by simp [L, hs, smul_eq_mul]
  let R := LinearMap.id - L.comp q
  let E : h ≃ₗ[ℝ] LinearMap.range i.toLinearMap := LinearEquiv.ofInjective i.toLinearMap hi
  let P : g →ₗ[ℝ] h :=
    E.symm.toLinearMap.comp (R.codRestrict _ (fun x ↦ (hker (R x)).mp (by
      change q (x - L (q x)) = 0
      rw [map_sub, hL, sub_self])))
  have hP (x : g) : i (P x) = x - L (q x) :=
    congrArg Subtype.val (E.apply_symm_apply ⟨R x, (hker _).mp (by
      change q (x - L (q x)) = 0
      rw [map_sub, hL, sub_self])⟩)
  have hd : i.toLinearMap.comp P + L.comp q = LinearMap.id := by
    ext x
    change i (P x) + L (q x) = x
    rw [hP, sub_add_cancel]
  have hr : P.comp (D.comp i.toLinearMap) = A := by
    ext x
    apply hi
    change i (P (D (i x))) = i (A x)
    rw [hP, show q (D (i x)) = 0 from (hker _).mpr ⟨A x, i.map_lie u x⟩,
      map_zero, sub_zero]
    exact (i.map_lie u x).symm
  have hq : q.comp (D.comp L) = a • LinearMap.id := by
    apply LinearMap.ext
    intro x
    change q ⁅i u, L x⁆ = a * x
    rw [ha, hL]
  have htrace : LinearMap.trace ℝ g D = 0 := by
    obtain ⟨e, f, hf⟩ := hbr
    change LinearMap.trace ℝ g ((LieAlgebra.ad ℝ g) (i u)) = 0
    rw [hf, (LieAlgebra.ad ℝ g).map_lie, LinearMap.trace_lie]
  have ht : LinearMap.trace ℝ g D = LinearMap.trace ℝ h A + a := by
    calc
      _ = LinearMap.trace ℝ g (D.comp (i.toLinearMap.comp P + L.comp q)) := by
        rw [hd, LinearMap.comp_id]
      _ = _ := by
        rw [LinearMap.comp_add, map_add]
        change LinearMap.trace ℝ g ((D.comp i.toLinearMap).comp P) +
          LinearMap.trace ℝ g ((D.comp L).comp q) = _
        rw [LinearMap.trace_comp_comm' P (D.comp i.toLinearMap),
          LinearMap.trace_comp_comm' q (D.comp L), hr, hq, map_smul,
          LinearMap.trace_id]
        simp
  linarith

end Trace

section Symplectic

variable {I : Type*} [Fintype I] [DecidableEq I]

local notation "Ax" => I ⊕ I
local notation "G" => LieAlgebra.Symplectic.sp I ℝ
local notation "M" => Matrix Ax Ax ℝ
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

private def oppositeAxis : Ax → Ax
  | .inl i => .inr i
  | .inr i => .inl i

local notation "opp" => oppositeAxis

omit [Fintype I] [DecidableEq I] in
private theorem oppositeAxis_involutive : Function.Involutive (opp : Ax → Ax) := by
  intro i
  cases i <;> rfl

omit [Fintype I] [DecidableEq I] in
private theorem oppositeAxis_weight (c : I → ℝ) (i : Ax) : w c (opp i) = -w c i := by
  cases i <;> simp [oppositeAxis, OrdinaryInduction.splitDiagonalWeights]

private theorem symplecticEntry_opposite_zero (X : G) (i j : Ax) (h : X.val i j = 0) :
    X.val (opp j) (opp i) = 0 := by
  have hX := X.property
  rw [← Matrix.fromBlocks_toBlocks X.val, fromBlocks_mem_symplecticLie_iff] at hX
  rcases i with i | i <;> rcases j with j | j
  · have he := congrArg (fun A : Matrix I I ℝ ↦ A j i) hX.1
    change X.val (.inr j) (.inr i) = -X.val (.inl i) (.inl j) at he
    simpa only [oppositeAxis, h, neg_zero] using he
  · have he := congrArg (fun A : Matrix I I ℝ ↦ A i j) hX.2.1
    change X.val (.inl j) (.inr i) = X.val (.inl i) (.inr j) at he
    exact he.trans h
  · have he := congrArg (fun A : Matrix I I ℝ ↦ A i j) hX.2.2
    change X.val (.inr j) (.inl i) = X.val (.inr i) (.inl j) at he
    exact he.trans h
  · have he := congrArg (fun A : Matrix I I ℝ ↦ A i j) hX.1
    change X.val (.inr i) (.inr j) = -X.val (.inl j) (.inl i) at he
    have hz : -X.val (.inl j) (.inl i) = 0 := he.symm.trans h
    exact neg_eq_zero.mp hz

/-- Coarsening a split flag by merging two adjacent signed lines enlarges
the refined parabolic Lie algebra by the opposite root direction. This
is detected by the matrix entry at the second row and first column. -/
private theorem twoLineParabolic_range_eq_entryKernel (c d : I → ℝ) (p q : Ax)
    (hqp : w c q < w c p)
    (hmono : ∀ i j, w d i < w d j → w c i < w c j)
    (hnew : ∀ i j, w c i < w c j → ¬ w d i < w d j →
      (i = q ∧ j = p) ∨ (i = opp p ∧ j = opp q)) :
    let P := lemma47SplitParabolicMatrixLie (S := ℝ) c
    let Q := lemma47SplitParabolicMatrixLie (S := ℝ) d
    let hPQ : P ≤ Q := fun _X hX i j hij ↦ hX (neg_lt_neg (hmono i j (neg_lt_neg_iff.mp hij)))
    let i := LieSubalgebra.inclusion hPQ
    ∀ X : Q, X.val.val q p = 0 ↔ X ∈ LinearMap.range i.toLinearMap := by
  intro P Q hPQ i X
  constructor
  · intro hX
    refine ⟨⟨X.val, ?_⟩, rfl⟩
    intro j k hjk
    have hlt := neg_lt_neg_iff.mp hjk
    by_cases hd : w d j < w d k
    · exact X.property (neg_lt_neg hd)
    · rcases hnew j k hlt hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hX
      · exact symplecticEntry_opposite_zero X.val q p hX
  · rintro ⟨Y, rfl⟩
    exact Y.property (neg_lt_neg hqp)


omit [Fintype I] [DecidableEq I] in
private theorem oppositeAxis_ne (i : Ax) : i ≠ opp i := by
  cases i <;> simp [oppositeAxis]

private def firstHalf : Ax → Bool
  | .inl _ => true
  | .inr _ => false

private def rootPartnerSign (p q : Ax) : ℝ :=
  if firstHalf p = firstHalf q then -1 else 1

omit [Fintype I] in
private theorem twoLineRoot_matrix (p q : Ax)
    (hpq : Sum.elim id id p ≠ Sum.elim id id q) :
    symplecticMatrixRootVector p q =
      Matrix.single p q 1 + Matrix.single (opp q) (opp p) (rootPartnerSign p q) := by
  rcases p with i | i <;> rcases q with j | j
  · ext (a | a) (b | b) <;>
      simp [symplecticMatrixRootVector, oppositeAxis, firstHalf, rootPartnerSign, Matrix.single_apply,
        apply_ite (Neg.neg : ℝ → ℝ), and_comm]
  · change Matrix.fromBlocks 0
        (if i = j then Matrix.single i j 1 else Matrix.single i j 1 + Matrix.single j i 1) 0 0 = _
    rw [if_neg (show i ≠ j from hpq)]
    ext (a | a) (b | b) <;> simp [oppositeAxis, firstHalf, rootPartnerSign, Matrix.single_apply, and_comm]
  · change Matrix.fromBlocks 0 0
        (if i = j then Matrix.single i j 1 else Matrix.single i j 1 + Matrix.single j i 1) 0 = _
    rw [if_neg (show i ≠ j from hpq)]
    ext (a | a) (b | b) <;> simp [oppositeAxis, firstHalf, rootPartnerSign, Matrix.single_apply, and_comm]
  · ext (a | a) (b | b) <;>
      simp [symplecticMatrixRootVector, oppositeAxis, firstHalf, rootPartnerSign, Matrix.single_apply,
        apply_ite (Neg.neg : ℝ → ℝ), and_comm]

/-- The difference of a symplectic matrix from the identity is
infinitesimally symplectic if its square is zero. -/
private theorem symplectic_sub_one_mem_lie_of_square_zero
    (g : Matrix.symplecticGroup I ℝ) (hDD : (g.val - 1) * (g.val - 1) = 0) :
    g.val - 1 ∈ LieAlgebra.Symplectic.sp I ℝ := by
  let D : M := g.val - 1
  let J₀ := Matrix.J I ℝ
  have hg : g.val = 1 + D := (sub_add_cancel g.val 1).symm.trans (add_comm D 1)
  have hInv : g.val * (1 - D) = 1 := by
    calc
      _ = 1 - D * D := by rw [hg]; noncomm_ring
      _ = 1 := by rw [show D * D = 0 from hDD, sub_zero]
  have hj : g.val.transpose * J₀ = J₀ * (1 - D) := by
    have hJ : g.val.transpose * J₀ * g.val = J₀ := SymplecticGroup.mem_iff'.mp g.property
    calc
      _ = (g.val.transpose * J₀) * (g.val * (1 - D)) := by rw [hInv, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, hJ]
  rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule]
  change D.transpose * J₀ = J₀ * (-D)
  simp only [hg, Matrix.transpose_add, Matrix.transpose_one, Matrix.add_mul, Matrix.one_mul,
    Matrix.mul_sub, Matrix.mul_one] at hj
  rw [sub_eq_add_neg] at hj
  rw [Matrix.mul_neg]
  exact add_left_cancel hj

/-- A symplectic matrix which differs from the identity only in the two
positions of a short root is in that one-dimensional root subgroup. Its
parameter is the entry at the prescribed row and column. -/
theorem symplectic_eq_one_add_shortRoot_of_support (p q : Ax)
    (hpq : Sum.elim id id p ≠ Sum.elim id id q) (g : Matrix.symplecticGroup I ℝ)
    (hs : ∀ i j, (g.val - 1) i j ≠ 0 →
      (i = p ∧ j = q) ∨ (i = opp q ∧ j = opp p)) :
    g.val = 1 + (g.val - 1) p q • symplecticMatrixRootVector p q := by
  let D : M := g.val - 1
  have ho (i : Ax) : Sum.elim id id (opp i) = Sum.elim id id i := by cases i <;> rfl
  have hn (i : Ax) : i ≠ opp i := by cases i <;> simp [oppositeAxis]
  have hDD : D * D = 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_contra h
    have hik : D i k ≠ 0 := fun hz ↦ h (by rw [hz, zero_mul])
    have hkj : D k j ≠ 0 := fun hz ↦ h (by rw [hz, mul_zero])
    rcases hs i k hik with ⟨_, hq⟩ | ⟨_, hp⟩ <;>
      rcases hs k j hkj with ⟨hp', _⟩ | ⟨hq', _⟩
    · exact hpq (congrArg (Sum.elim id id) (hp'.symm.trans hq))
    · exact hn q (hq.symm.trans hq')
    · exact hn p (hp'.symm.trans hp)
    · exact hpq (by simpa only [ho] using congrArg (Sum.elim id id) (hp.symm.trans hq'))
  have hg : g.val = 1 + D := (sub_add_cancel g.val 1).symm.trans (add_comm D 1)
  have hD := symplectic_sub_one_mem_lie_of_square_zero g hDD
  let E : G := ⟨symplecticMatrixRootVector p q, symplecticMatrixRootVector_mem p q⟩
  let Y : G := (⟨D, hD⟩ : G) - (D p q) • E
  have hzero : Y.val p q = 0 := by
    change D p q - D p q * symplecticMatrixRootVector p q p q = 0
    rw [symplecticMatrixRootVector_apply, mul_one, sub_self]
  have hzero' := symplecticEntry_opposite_zero Y p q hzero
  have hY : Y.val = 0 := by
    ext i j
    rw [Matrix.zero_apply]
    by_cases ha : p = i ∧ q = j
    · obtain ⟨rfl, rfl⟩ := ha
      exact hzero
    by_cases hb : opp q = i ∧ opp p = j
    · obtain ⟨rfl, rfl⟩ := hb
      exact hzero'
    have hz : D i j = 0 := by
      by_contra h
      rcases hs i j h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact ha ⟨h₁.symm, h₂.symm⟩
      · exact hb ⟨h₁.symm, h₂.symm⟩
    change D i j - D p q * symplecticMatrixRootVector p q i j = 0
    rw [twoLineRoot_matrix p q hpq]
    simp only [hz, Matrix.add_apply, Matrix.single_apply, if_neg ha, if_neg hb,
      add_zero, mul_zero, sub_zero]
  change D - (D p q) • symplecticMatrixRootVector p q = 0 at hY
  exact hg.trans (congrArg (1 + ·) (sub_eq_zero.mp hY))


/-- The sum of the short root vectors from the grade $b$ to the grade
$a$, with coefficients prescribed on their positive signed coordinates. -/
def splitFlagRectangleRootSum (c : I → ℝ) (a b : ℝ)
    (u : {i : Ax // w c i = a} → {j : Ax // w c j = b} → ℝ) : G :=
  ∑ p, ∑ q, u p q • (⟨symplecticMatrixRootVector p.val q.val,
    symplecticMatrixRootVector_mem p.val q.val⟩ : G)

omit [Fintype I] [DecidableEq I] in
private theorem distinct_pairs_of_positive_grade_lt (c : I → ℝ) {p q : Ax}
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hp : w c p = a) (hq : w c q = b) :
    Sum.elim id id p ≠ Sum.elim id id q := by
  rcases p with p | p <;> rcases q with q | q <;> intro h <;>
    change p = q at h <;> subst q <;> simp only [OrdinaryInduction.splitDiagonalWeights, Sum.elim_inl, Sum.elim_inr] at hp hq <;> linarith

private def symplecticCoordinate (i j : Ax) : G →ₗ[ℝ] ℝ where
  toFun X := X.val i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem splitFlagRectangleRootSum_pos_entry (c : I → ℝ) {a b : ℝ}
    (ha : 0 < a) (hab : a < b)
    (u : {i : Ax // w c i = a} → {j : Ax // w c j = b} → ℝ)
    (i : {i : Ax // w c i = a}) (j : {j : Ax // w c j = b}) :
    (splitFlagRectangleRootSum c a b u).val i.val j.val = u i j := by
  have hroot (p : {p : Ax // w c p = a}) (q : {q : Ax // w c q = b}) :
      symplecticMatrixRootVector p.val q.val i.val j.val =
        if p = i ∧ q = j then 1 else 0 := by
    have hne := distinct_pairs_of_positive_grade_lt c ha hab p.property q.property
    have hneg : opp q.val ≠ i.val := by
      intro h
      have hv := congrArg (w c) h
      rw [oppositeAxis_weight, q.property, i.property] at hv
      linarith
    rw [twoLineRoot_matrix _ _ hne]
    simp [Matrix.single_apply, hneg, Subtype.val_inj]
  change symplecticCoordinate i.val j.val (splitFlagRectangleRootSum c a b u) = _
  simp only [splitFlagRectangleRootSum, map_sum, map_smul]
  change (∑ p, ∑ q, u p q * symplecticMatrixRootVector p.val q.val i.val j.val) = _
  simp only [hroot, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro q _ hq
      simp [hq]
    · simp
  · intro p _ hp
    simp [hp]
  · simp

private theorem splitFlagRectangleRootSum_support (c : I → ℝ) {a b : ℝ}
    (ha : 0 < a) (hab : a < b)
    (u : {i : Ax // w c i = a} → {j : Ax // w c j = b} → ℝ)
    (i j : Ax) (h : ¬ ((w c i = a ∧ w c j = b) ∨ (w c i = -b ∧ w c j = -a))) :
    (splitFlagRectangleRootSum c a b u).val i j = 0 := by
  change symplecticCoordinate i j (splitFlagRectangleRootSum c a b u) = _
  simp only [splitFlagRectangleRootSum, map_sum, map_smul]
  change (∑ p, ∑ q, u p q * symplecticMatrixRootVector p.val q.val i j) = _
  refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
  have hne := distinct_pairs_of_positive_grade_lt c ha hab p.property q.property
  have hp : ¬(p.val = i ∧ q.val = j) := by
    rintro ⟨rfl, rfl⟩
    exact h (Or.inl ⟨p.property, q.property⟩)
  have hq : ¬(opp q.val = i ∧ opp p.val = j) := by
    rintro ⟨rfl, rfl⟩
    exact h (Or.inr ⟨(oppositeAxis_weight c q.val).trans (congrArg Neg.neg q.property),
      (oppositeAxis_weight c p.val).trans (congrArg Neg.neg p.property)⟩)
  rw [twoLineRoot_matrix _ _ hne]
  simp [hp, hq]

omit [DecidableEq I] in
private theorem splitFlagRectangle_mul_eq_zero (c : I → ℝ) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (D E : M)
    (hD : ∀ i j : Ax, D i j ≠ 0 → (w c i = a ∧ w c j = b) ∨ (w c i = -b ∧ w c j = -a))
    (hE : ∀ i j : Ax, E i j ≠ 0 → (w c i = a ∧ w c j = b) ∨ (w c i = -b ∧ w c j = -a)) :
    D * E = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_contra h
  have hik : D i k ≠ 0 := fun hz ↦ h (by rw [hz, zero_mul])
  have hkj : E k j ≠ 0 := fun hz ↦ h (by rw [hz, mul_zero])
  rcases hD i k hik with h₁ | h₁ <;> rcases hE k j hkj with h₂ | h₂ <;>
    linarith [h₁.2, h₂.1]

/-- The additive rectangular coordinate group embeds in the symplectic
group through the corresponding short root matrices. -/
def splitFlagRectangleRootHom (c : I → ℝ) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Multiplicative ({i : Ax // w c i = a} → {j : Ax // w c j = b} → ℝ) →*
      Matrix.symplecticGroup I ℝ := by
  let F (u : {i : Ax // w c i = a} → {j : Ax // w c j = b} → ℝ) : M :=
    (splitFlagRectangleRootSum c a b u).val
  have hzero (u v : {i : Ax // w c i = a} → {j : Ax // w c j = b} → ℝ) : F u * F v = 0 := by
    apply splitFlagRectangle_mul_eq_zero c ha hab
    · intro i j h
      by_contra hn
      exact h (splitFlagRectangleRootSum_support c ha hab u i j hn)
    · intro i j h
      by_contra hn
      exact h (splitFlagRectangleRootSum_support c ha hab v i j hn)
  have hgroup (u : {i : Ax // w c i = a} → {j : Ax // w c j = b} → ℝ) :
      1 + F u ∈ Matrix.symplecticGroup I ℝ := by
    let J₀ := Matrix.J I ℝ
    have hf : F u ∈ LieAlgebra.Symplectic.sp I ℝ := (splitFlagRectangleRootSum c a b u).property
    rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra,
      mem_skewAdjointMatricesSubmodule] at hf
    change (F u).transpose * J₀ = J₀ * (-F u) at hf
    apply SymplecticGroup.mem_iff'.mpr
    change (1 + F u).transpose * J₀ * (1 + F u) = J₀
    calc
      _ = J₀ - J₀ * (F u * F u) := by
        rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.add_mul, Matrix.one_mul, hf, Matrix.mul_neg]
        noncomm_ring
      _ = _ := by rw [hzero, Matrix.mul_zero, sub_zero]
  refine
    { toFun := fun u ↦ ⟨1 + F u.toAdd, hgroup u.toAdd⟩
      map_one' := ?_
      map_mul' := ?_ }
  · apply Subtype.ext
    change 1 + F 0 = 1
    have hf : splitFlagRectangleRootSum c a b 0 = 0 := by simp [splitFlagRectangleRootSum]
    rw [show F 0 = 0 from congrArg Subtype.val hf, add_zero]
  · intro u v
    apply Subtype.ext
    change 1 + F (u.toAdd + v.toAdd) = (1 + F u.toAdd) * (1 + F v.toAdd)
    have hsum : splitFlagRectangleRootSum c a b (u.toAdd + v.toAdd) =
        splitFlagRectangleRootSum c a b u.toAdd + splitFlagRectangleRootSum c a b v.toAdd := by
      simp only [splitFlagRectangleRootSum, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    rw [show F (u.toAdd + v.toAdd) = F u.toAdd + F v.toAdd from congrArg Subtype.val hsum]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hzero, add_zero]
    ac_rfl

theorem splitFlagRectangleRootHom_injective (c : I → ℝ) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Function.Injective (splitFlagRectangleRootHom c ha hab) := by
  intro u v h
  change u.toAdd = v.toAdd
  funext i j
  have h' := congrArg (fun g : Matrix.symplecticGroup I ℝ ↦ g.val i.val j.val) h
  change (1 : M) i.val j.val + (splitFlagRectangleRootSum c a b u.toAdd).val i.val j.val =
    (1 : M) i.val j.val + (splitFlagRectangleRootSum c a b v.toAdd).val i.val j.val at h'
  rw [splitFlagRectangleRootSum_pos_entry c ha hab, splitFlagRectangleRootSum_pos_entry c ha hab] at h'
  exact add_left_cancel h'

/-- The opposite rectangular root group of two distinct positive grades
has one independent matrix coordinate for each pair of their axes. -/
theorem splitFlag_symplectic_rectangle_iff (c : I → ℝ) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (g : Matrix.symplecticGroup I ℝ) :
    (∀ i j : Ax, (g.val - 1) i j ≠ 0 →
      (w c i = a ∧ w c j = b) ∨ (w c i = -b ∧ w c j = -a)) ↔
    ∃ u : {i : Ax // w c i = a} → {j : Ax // w c j = b} → ℝ,
      g.val = 1 + (splitFlagRectangleRootSum c a b u).val := by
  let D := g.val - 1
  constructor
  · intro hs
    have hDD : D * D = 0 := splitFlagRectangle_mul_eq_zero c ha hab D D hs hs
    let u (p : {i : Ax // w c i = a}) (q : {j : Ax // w c j = b}) := D p.val q.val
    let Y : G := ⟨D, symplectic_sub_one_mem_lie_of_square_zero g hDD⟩ -
      splitFlagRectangleRootSum c a b u
    have hpos (i j : Ax) (hi : w c i = a) (hj : w c j = b) : Y.val i j = 0 := by
      change D i j - (splitFlagRectangleRootSum c a b u).val i j = 0
      rw [splitFlagRectangleRootSum_pos_entry c ha hab u ⟨i, hi⟩ ⟨j, hj⟩]
      exact sub_self _
    have hzero : Y.val = 0 := by
      ext i j
      rw [Matrix.zero_apply]
      by_cases h : (w c i = a ∧ w c j = b) ∨ (w c i = -b ∧ w c j = -a)
      · rcases h with ⟨hi, hj⟩ | ⟨hi, hj⟩
        · exact hpos i j hi hj
        · have h' := symplecticEntry_opposite_zero Y (opp j) (opp i)
            (hpos (opp j) (opp i) (by rw [oppositeAxis_weight, hj, neg_neg])
              (by rw [oppositeAxis_weight, hi, neg_neg]))
          simpa only [oppositeAxis_involutive i, oppositeAxis_involutive j] using h'
      · change D i j - (splitFlagRectangleRootSum c a b u).val i j = 0
        rw [splitFlagRectangleRootSum_support c ha hab u i j h]
        exact sub_eq_zero.mpr (not_not.mp (mt (hs i j) h))
    refine ⟨u, ?_⟩
    change D - (splitFlagRectangleRootSum c a b u).val = 0 at hzero
    calc
      g.val = 1 + D := (sub_add_cancel g.val 1).symm.trans (add_comm D 1)
      _ = _ := congrArg (1 + ·) (sub_eq_zero.mp hzero)
  · rintro ⟨u, hu⟩ i j hn
    by_contra h
    have hz := splitFlagRectangleRootSum_support c ha hab u i j h
    apply hn
    rw [hu, add_sub_cancel_left, hz]

/-- The signed defining coordinates of the difference coroot on two distinct
symplectic coordinate pairs. -/
private def twoLineCorootWeight (p q i : Ax) : ℝ :=
  (if p = i then 1 else 0) - (if q = i then 1 else 0) +
  (if opp q = i then 1 else 0) - (if opp p = i then 1 else 0)

private theorem twoLineCoroot_bracket (p q : Ax)
    (hpq : Sum.elim id id p ≠ Sum.elim id id q) :
    ⁅symplecticMatrixRootVector p q, symplecticMatrixRootVector q p⁆ =
      Matrix.diagonal (twoLineCorootWeight p q) := by
  have hsign : rootPartnerSign q p = rootPartnerSign p q := by simp [rootPartnerSign, eq_comm]
  have hsq : rootPartnerSign p q * rootPartnerSign p q = 1 := by unfold rootPartnerSign; split <;> norm_num
  have hbase (i : Ax) : Sum.elim id id (opp i) = Sum.elim id id i := by
    cases i <;> rfl
  have h₁ : q ≠ opp p := fun eq ↦ hpq.symm ((congrArg (Sum.elim id id) eq).trans (hbase p))
  have h₂ : p ≠ opp q := fun eq ↦ hpq ((congrArg (Sum.elim id id) eq).trans (hbase q))
  rw [twoLineRoot_matrix p q hpq, twoLineRoot_matrix q p hpq.symm, hsign, Ring.lie_def]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne _ _ _ _ h₁, Matrix.single_mul_single_of_ne _ _ _ _ h₁.symm,
    Matrix.single_mul_single_of_ne _ _ _ _ h₂, Matrix.single_mul_single_of_ne _ _ _ _ h₂.symm,
    mul_one, hsq, add_zero, zero_add]
  ext i j
  by_cases h : i = j
  · subst j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.single_apply, and_self,
      Matrix.diagonal_apply_eq, twoLineCorootWeight]
    ring
  · simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.single_apply,
      Matrix.diagonal_apply_ne _ h]
    have h' (u : Ax) : ¬(u = i ∧ u = j) := fun e ↦ h (e.1.symm.trans e.2)
    simp only [if_neg (h' _), add_zero, sub_zero]

private theorem twoLineRoot_mem_parabolic (c : I → ℝ) (p q : Ax)
    (hpq : Sum.elim id id p ≠ Sum.elim id id q) (h : w c q ≤ w c p) :
    (⟨symplecticMatrixRootVector p q, symplecticMatrixRootVector_mem _ _⟩ : G)
      ∈ lemma47SplitParabolicMatrixLie (S := ℝ) c := by
  intro i j hij
  have hij' : w c i < w c j := neg_lt_neg_iff.mp hij
  have ha : ¬(p = i ∧ q = j) := by
    rintro ⟨rfl, rfl⟩
    exact (not_lt_of_ge h) hij'
  have hb : ¬(opp q = i ∧ opp p = j) := by
    rintro ⟨rfl, rfl⟩
    simp only [oppositeAxis_weight] at hij'
    exact (not_lt_of_ge h) (neg_lt_neg_iff.mp hij')
  change symplecticMatrixRootVector p q i j = 0
  rw [twoLineRoot_matrix p q hpq]
  simp only [Matrix.add_apply, Matrix.single_apply, if_neg ha, if_neg hb, add_zero]

/-- On the coroot of a two-line exchange, the adjoint trace of the refined
parabolic is two. The coarsened parabolic contains both opposite roots and
its trace vanishes on their bracket. The quotient is the one-dimensional
opposite root space of coroot weight minus two. -/
private theorem twoLineParabolic_trace_ad_coroot (c d : I → ℝ) (p q : Ax)
    (hpq : Sum.elim id id p ≠ Sum.elim id id q)
    (hqp : w c q < w c p)
    (hmerge : w d q = w d p)
    (hmono : ∀ i j, w d i < w d j → w c i < w c j)
    (hnew : ∀ i j, w c i < w c j → ¬ w d i < w d j →
      (i = q ∧ j = p) ∨ (i = opp p ∧ j = opp q))
    (H : lemma47SplitParabolicMatrixLie (S := ℝ) c)
    (hH : H.val.val = Matrix.diagonal (twoLineCorootWeight p q)) :
    LinearMap.trace ℝ _ (LieAlgebra.ad ℝ _ H) = 2 := by
  let P := lemma47SplitParabolicMatrixLie (S := ℝ) c
  let Q := lemma47SplitParabolicMatrixLie (S := ℝ) d
  have hPQ : P ≤ Q := fun _X hX i j hij ↦ hX (neg_lt_neg (hmono i j (neg_lt_neg_iff.mp hij)))
  let i := LieSubalgebra.inclusion hPQ
  let e : Q := ⟨⟨symplecticMatrixRootVector p q, symplecticMatrixRootVector_mem _ _⟩,
    twoLineRoot_mem_parabolic d p q hpq hmerge.le⟩
  let f : Q := ⟨⟨symplecticMatrixRootVector q p, symplecticMatrixRootVector_mem _ _⟩,
    twoLineRoot_mem_parabolic d q p hpq.symm hmerge.ge⟩
  let l : Q →ₗ[ℝ] ℝ :=
    { toFun := fun X ↦ X.val.val q p
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hf : l f = 1 := symplecticMatrixRootVector_apply q p
  have hker (X : Q) : l X = 0 ↔ X ∈ LinearMap.range i.toLinearMap :=
    twoLineParabolic_range_eq_entryKernel c d p q hqp hmono hnew X
  have hbr : i H = ⁅e, f⁆ := by
    apply Subtype.ext
    apply Subtype.ext
    exact hH.trans (twoLineCoroot_bracket p q hpq).symm
  have hw : twoLineCorootWeight p q q - twoLineCorootWeight p q p = -2 := by
    have hne : p ≠ q := fun h ↦ hpq (congrArg (Sum.elim id id) h)
    have hn₁ : opp p ≠ q := fun h ↦ hpq (by
      cases p <;> simpa only [oppositeAxis, Sum.elim_inl, Sum.elim_inr] using
        congrArg (Sum.elim id id) h)
    have hn₂ : opp q ≠ p := fun h ↦ hpq.symm (by
      cases q <;> simpa only [oppositeAxis, Sum.elim_inl, Sum.elim_inr] using
        congrArg (Sum.elim id id) h)
    norm_num [twoLineCorootWeight, hne, hne.symm, hn₁, hn₂, (oppositeAxis_ne p).symm,
      (oppositeAxis_ne q).symm]
  have hact (X : Q) : l ⁅i H, X⁆ = (-2 : ℝ) * l X := by
    change (H.val.val * X.val.val - X.val.val * H.val.val) q p = _
    rw [hH, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    change _ = (-2 : ℝ) * X.val.val q p
    rw [← hw]
    ring
  have hi : Function.Injective i := by
    intro A B eq
    exact Subtype.ext (congrArg (fun Z : Q ↦ Z.val) eq)
  simpa using trace_ad_eq_neg_of_one_coordinate i hi H l f hf hker (-2) hact ⟨e, f, hbr⟩


private def mergeTwoLineGrades (a b x : ℝ) : ℝ :=
  if a ≤ x ∧ x ≤ b then a else if a ≤ -x ∧ -x ≤ b then -a else x

private theorem mergeTwoLineGrades_odd (a b : ℝ) (ha : 0 < a) (x : ℝ) :
    mergeTwoLineGrades a b (-x) = -mergeTwoLineGrades a b x := by
  unfold mergeTwoLineGrades
  rw [neg_neg]
  split_ifs <;> grind

private theorem mergeTwoLineGrades_monotone (a b : ℝ) (ha : 0 < a) :
    Monotone (mergeTwoLineGrades a b) := by
  intro x y hxy
  unfold mergeTwoLineGrades
  split_ifs <;> grind

private theorem mergeTwoLineGrades_lost (a b : ℝ) (ha : 0 < a) {x y : ℝ} (h : x < y)
    (hc : ¬mergeTwoLineGrades a b x < mergeTwoLineGrades a b y) :
    (a ≤ x ∧ x ≤ b) ∧ (a ≤ y ∧ y ≤ b) ∨
      (a ≤ -x ∧ -x ≤ b) ∧ (a ≤ -y ∧ -y ≤ b) := by
  unfold mergeTwoLineGrades at hc
  split_ifs at hc <;> grind

/-- Two adjacent positive singleton grades admit a common coarsening
in which exactly their two ordered comparisons and their paired
negative comparisons are lost. -/
private theorem exists_twoLine_adjacentGradeMerge (c : I → ℝ) (p q : Ax)
    (hq : 0 < w c q) (hqp : w c q < w c p)
    (hadj : ∀ i, w c q ≤ w c i → w c i ≤ w c p → i = q ∨ i = p) :
    ∃ d : I → ℝ, w d q = w d p ∧
      (∀ i j, w d i < w d j → w c i < w c j) ∧
      (∀ i j, w c i < w c j → ¬w d i < w d j →
        (i = q ∧ j = p) ∨ (i = opp p ∧ j = opp q)) := by
  let g := mergeTwoLineGrades (w c q) (w c p)
  let d : I → ℝ := g ∘ c
  have hd (i : Ax) : w d i = g (w c i) := by
    cases i with
    | inl i => rfl
    | inr i => exact (mergeTwoLineGrades_odd _ _ hq (c i)).symm
  have hm : w d q = w d p := by
    rw [hd, hd]
    simp [g, mergeTwoLineGrades, hqp.le]
  have hmono (i j : Ax) (h : w d i < w d j) : w c i < w c j := by
    rw [hd, hd] at h
    exact lt_of_not_ge (fun hn ↦ (not_lt_of_ge (mergeTwoLineGrades_monotone _ _ hq hn)) h)
  have hnew (i j : Ax) (h : w c i < w c j) (hn : ¬w d i < w d j) :
      (i = q ∧ j = p) ∨ (i = opp p ∧ j = opp q) := by
    rw [hd, hd] at hn
    rcases mergeTwoLineGrades_lost _ _ hq h hn with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · left
      rcases hadj i hi.1 hi.2 with rfl | rfl <;>
        rcases hadj j hj.1 hj.2 with rfl | rfl
      · exact (lt_irrefl _ h).elim
      · exact ⟨rfl, rfl⟩
      · exact (lt_asymm h hqp).elim
      · exact (lt_irrefl _ h).elim
    · have ha (k : Ax) (hk : w c q ≤ -w c k ∧ -w c k ≤ w c p) :
          opp k = q ∨ opp k = p := by
        exact hadj _ ((oppositeAxis_weight c k).symm ▸ hk.1)
          ((oppositeAxis_weight c k).symm ▸ hk.2)
      have hneg : w c (opp j) < w c (opp i) := by
        simpa only [oppositeAxis_weight] using neg_lt_neg h
      right
      have hu : opp i = p := by
        rcases ha i hi with e | e
        · rcases ha j hj with f | f
          · rw [e, f] at hneg
            exact (lt_irrefl _ hneg).elim
          · rw [e, f] at hneg
            exact (lt_asymm hneg hqp).elim
        · exact e
      have hv : opp j = q := by
        rcases ha j hj with e | e
        · exact e
        · rw [hu, e] at hneg
          exact (lt_irrefl _ hneg).elim
      exact ⟨(oppositeAxis_involutive i).symm.trans (congrArg opp hu),
        (oppositeAxis_involutive j).symm.trans (congrArg opp hv)⟩
  exact ⟨d, hm, hmono, hnew⟩

omit [Fintype I] [DecidableEq I] in
/-- Exchanging adjacent positive grades and their negatives preserves
the graded eigenspaces. The strict reversals involve exactly the two
positive grades and their negative counterparts. The grades may have
arbitrary multiplicities. -/
theorem exists_splitFlag_adjacentPositiveGradeSwap (c : I → ℝ) {a b : ℝ}
    (ha : 0 < a) (hab : a < b)
    (hgap : ∀ i : Ax, a ≤ w c i → w c i ≤ b → w c i = a ∨ w c i = b) :
    ∃ y d : I → ℝ,
      (∀ i : Ax, w c i = a ∨ w c i = b → w d i = a) ∧
      (∀ i j : Ax, w d i < w d j → w c i < w c j ∧ w y i < w y j) ∧
      (∀ i j : Ax, w y i = w y j ↔ w c i = w c j) ∧
      ∀ i j : Ax, (w c i < w c j ∧ w y j < w y i) ↔
        (w c i = a ∧ w c j = b) ∨ (w c i = -b ∧ w c j = -a) := by
  let f := mergeTwoLineGrades a b
  let s := Equiv.swap a b
  let E (t : ℝ) := if t < 0 then -s (-t) else s t
  have hb := ha.trans hab
  have hs0 : s 0 = 0 := Equiv.swap_apply_of_ne_of_ne ha.ne hb.ne
  have hpos {t : ℝ} (ht : 0 < t) : 0 < s t := by
    rw [show s t = _ from Equiv.swap_apply_def a b t]
    split_ifs <;> assumption
  have hnonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ s t := by
    rcases ht.eq_or_lt with h | h
    · rw [← h, hs0]
    · exact (hpos h).le
  have hodd (t : ℝ) : E (-t) = -E t := by
    rcases lt_trichotomy t 0 with ht | ht | ht
    · simp [E, ht, not_lt_of_ge (neg_pos.mpr ht).le]
    · simp [E, ht, hs0]
    · simp [E, neg_lt_zero.mpr ht, not_lt_of_ge ht.le]
  have hinj : Function.Injective E := by
    intro u v h
    by_cases hu : u < 0 <;> by_cases hv : v < 0 <;> simp only [E, hu, hv, if_true, if_false] at h
    · exact neg_injective (s.injective (neg_injective h))
    · linarith [hpos (neg_pos.mpr hu), hnonneg (le_of_not_gt hv)]
    · linarith [hnonneg (le_of_not_gt hu), hpos (neg_pos.mpr hv)]
    · exact s.injective h
  have hEa : E a = b := (if_neg (not_lt_of_ge ha.le)).trans (Equiv.swap_apply_left a b)
  have hEb : E b = a := (if_neg (not_lt_of_ge hb.le)).trans (Equiv.swap_apply_right a b)
  have hfa : f a = a := if_pos ⟨le_rfl, hab.le⟩
  have hfb : f b = a := if_pos ⟨hab.le, le_rfl⟩
  have hf₀ (t : ℝ) (ht : 0 ≤ t) : f (E t) = f t := by
    by_cases hta : t = a
    · rw [hta, hEa, hfb, hfa]
    by_cases htb : t = b
    · rw [htb, hEb, hfb, hfa]
    rw [show E t = t from (if_neg (not_lt_of_ge ht)).trans (Equiv.swap_apply_of_ne_of_ne hta htb)]
  have hf (t : ℝ) : f (E t) = f t := by
    by_cases ht : 0 ≤ t
    · exact hf₀ t ht
    have h := hf₀ (-t) (neg_nonneg.mpr (le_of_not_ge ht))
    rw [hodd] at h
    change mergeTwoLineGrades a b (-(E t)) = mergeTwoLineGrades a b (-t) at h
    rw [mergeTwoLineGrades_odd a b ha, mergeTwoLineGrades_odd a b ha] at h
    exact neg_injective h
  let y := E ∘ c
  let d := f ∘ c
  have hy (i : Ax) : w y i = E (w c i) := by
    cases i with
    | inl i => rfl
    | inr i => exact (hodd (c i)).symm
  have hd (i : Ax) : w d i = f (w c i) := by
    cases i with
    | inl i => rfl
    | inr i => exact (mergeTwoLineGrades_odd a b ha (c i)).symm
  have hdy (i : Ax) : w d i = f (w y i) := (hd i).trans (by rw [hy, hf])
  have hmono := mergeTwoLineGrades_monotone a b ha
  have hgap' {r t : Ax} (hr : a ≤ w c r ∧ w c r ≤ b) (ht : a ≤ w c t ∧ w c t ≤ b)
      (h : w c r < w c t) : w c r = a ∧ w c t = b := by
    rcases hgap r hr.1 hr.2 with h₁ | h₁ <;>
      rcases hgap t ht.1 ht.2 with h₂ | h₂ <;>
      constructor <;> linarith
  refine ⟨y, d, ?_, ?_, fun i j ↦ by rw [hy, hy, hinj.eq_iff], ?_⟩
  · rintro i (h | h)
    · rw [hd, h, hfa]
    · rw [hd, h, hfb]
  · intro i j h
    exact ⟨lt_of_not_ge (fun h' ↦ (not_lt_of_ge (hmono h')) (by simpa only [hd] using h)),
      lt_of_not_ge (fun h' ↦ (not_lt_of_ge (hmono h')) (by simpa only [hdy] using h))⟩
  · intro i j
    constructor
    · rintro ⟨h, h'⟩
      have hl : ¬ f (w c i) < f (w c j) := by
        rw [← hd, ← hd, hdy, hdy]
        exact not_lt_of_ge (hmono h'.le)
      rcases mergeTwoLineGrades_lost a b ha h hl with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · exact Or.inl (hgap' hi hj h)
      · have hneg : w c (opp j) < w c (opp i) := by
          simpa only [oppositeAxis_weight] using neg_lt_neg h
        have he := hgap' (r := opp j) (t := opp i)
          (by simpa only [oppositeAxis_weight] using hj)
          (by simpa only [oppositeAxis_weight] using hi) hneg
        rw [oppositeAxis_weight, oppositeAxis_weight] at he
        exact Or.inr ⟨by linarith [he.2], by linarith [he.1]⟩
    · rintro (⟨hi, hj⟩ | ⟨hi, hj⟩)
      · rw [hy, hy, hi, hj, hEa, hEb]
        exact ⟨hab, hab⟩
      · rw [hy, hy, hi, hj, hodd, hodd, hEa, hEb]
        exact ⟨neg_lt_neg hab, neg_lt_neg hab⟩

/-- Exchanging adjacent positive singleton grades and their negatives
preserves the original split Levi. The only strict reversals are the
two entries of the opposite short root. -/
theorem exists_twoLine_adjacentGradeSwap (c : I → ℝ) (p q : Ax)
    (hq : 0 < w c q) (hqp : w c q < w c p)
    (hadj : ∀ i, w c q ≤ w c i → w c i ≤ w c p → i = q ∨ i = p) :
    ∃ y d : I → ℝ, w d q = w d p ∧
      (∀ i j, w d i < w d j → w c i < w c j ∧ w y i < w y j) ∧
      (∀ i j, w y i = w y j ↔ w c i = w c j) ∧
      (∀ i j, (w c i < w c j ∧ w y j < w y i) ↔
        (i = q ∧ j = p) ∨ (i = opp p ∧ j = opp q)) := by
  have hg (i : Ax) (hi : w c q ≤ w c i) (hj : w c i ≤ w c p) :
      w c i = w c q ∨ w c i = w c p := (hadj i hi hj).imp (congrArg (w c)) (congrArg (w c))
  obtain ⟨y, d, htie, hmono, heq, hrev⟩ := exists_splitFlag_adjacentPositiveGradeSwap c hq hqp hg
  have ha (i : Ax) : w c i = w c q ↔ i = q := by
    constructor
    · intro h
      rcases hadj i h.ge (h.trans_le hqp.le) with hi | hi
      · exact hi
      · exact (hqp.ne ((congrArg (w c) hi).symm.trans h).symm).elim
    · rintro rfl
      rfl
  have hb (i : Ax) : w c i = w c p ↔ i = p := by
    constructor
    · intro h
      rcases hadj i (hqp.le.trans h.ge) h.le with hi | hi
      · exact (hqp.ne ((congrArg (w c) hi).symm.trans h)).elim
      · exact hi
    · rintro rfl
      rfl
  have hneg (i k : Ax) (h : ∀ j, w c j = w c k ↔ j = k) :
      w c i = -w c k ↔ i = opp k := by
    constructor
    · intro hi
      have hk := (h (opp i)).mp (by rw [oppositeAxis_weight, hi, neg_neg])
      exact (oppositeAxis_involutive i).symm.trans (congrArg opp hk)
    · rintro rfl
      exact oppositeAxis_weight c k
  refine ⟨y, d, (htie q (Or.inl rfl)).trans (htie p (Or.inr rfl)).symm, hmono, heq, ?_⟩
  intro i j
  simpa only [ha, hb, hneg i p hb, hneg j q ha] using hrev i j

private theorem splitFlagLevi_eq_of_equal_grades {n : ℕ} (c y : Fin n → ℝ)
    (heq : ∀ i j : Fin n ⊕ Fin n, w y i = w y j ↔ w c i = w c j) :
    symplecticSplitFlagParabolic c ⊓ symplecticSplitFlagParabolic (-c) =
      symplecticSplitFlagParabolic y ⊓ symplecticSplitFlagParabolic (-y) := by
  ext g
  rw [mem_symplecticSplitFlagLevi_iff_commute, mem_symplecticSplitFlagLevi_iff_commute]
  have hc (x : Fin n → ℝ) : Commute g.val (Matrix.diagonal (w x)) ↔
      ∀ i j, w x i ≠ w x j → g.val i j = 0 :=
    commute_realDiagonal_iff_support (R := ℝ) (w x) g.val
  rw [hc c, hc y]
  exact ⟨fun h i j hij ↦ h i j (fun eq ↦ hij ((heq i j).mpr eq)),
    fun h i j hij ↦ h i j (fun eq ↦ hij ((heq i j).mp eq))⟩

/-- At an adjacent two-line exchange the associated flag parabolics have
the same Levi. The intersection of the old opposite radical with the
new radical consists of the matrices in the opposite short root group. -/
theorem exists_twoLine_adjacentRadicalIntersection {n : ℕ} (c : Fin n → ℝ)
    (p q : Fin n ⊕ Fin n) (hpq : Sum.elim id id p ≠ Sum.elim id id q)
    (hq : 0 < w c q) (hqp : w c q < w c p)
    (hadj : ∀ i, w c q ≤ w c i → w c i ≤ w c p → i = q ∨ i = p) :
    let Flag := @symplecticSplitFlagParabolic (Fin n) _ _
    ∃ y d : Fin n → ℝ, w d q = w d p ∧
      (∀ i j, w d i < w d j → w c i < w c j ∧ w y i < w y j) ∧
      w y p < w y q ∧
      Flag c ⊓ Flag (-c) = Flag y ⊓ Flag (-y) ∧
      ∀ g : Matrix.symplecticGroup (Fin n) ℝ,
        (∃ h₁ : g ∈ Flag (-c), ∃ h₂ : g ∈ Flag y,
          splitFlagLeviRetraction (-c) ⟨g, h₁⟩ = 1 ∧
          splitFlagLeviRetraction y ⟨g, h₂⟩ = 1) ↔
        ∃ t : ℝ, g.val = 1 + t • symplecticMatrixRootVector q p := by
  intro Flag
  obtain ⟨y, d, htie, hmono, heq, hrev⟩ := exists_twoLine_adjacentGradeSwap c p q hq hqp hadj
  have hy : w y p < w y q := ((hrev q p).mpr (Or.inl ⟨rfl, rfl⟩)).2
  refine ⟨y, d, htie, hmono, hy, splitFlagLevi_eq_of_equal_grades c y heq, ?_⟩
  intro g
  rw [splitFlag_oppositeRadical_inter_radical_iff_support]
  constructor
  · intro h
    exact ⟨(g.val - 1) q p, symplectic_eq_one_add_shortRoot_of_support q p hpq.symm g
      (fun i j hn ↦ (hrev i j).mp (h i j hn))⟩
  · rintro ⟨t, ht⟩ i j hn
    apply (hrev i j).mpr
    by_contra h
    have ha : ¬ (q = i ∧ p = j) := fun hn ↦ h (Or.inl ⟨hn.1.symm, hn.2.symm⟩)
    have hb : ¬ (opp p = i ∧ opp q = j) := fun hn ↦ h (Or.inr ⟨hn.1.symm, hn.2.symm⟩)
    apply hn
    rw [ht, add_sub_cancel_left, twoLineRoot_matrix q p hpq.symm]
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.single_apply, if_neg ha, if_neg hb,
      add_zero, smul_zero]

/-- At an exchange of adjacent positive grades, the two associated
parabolics have the same Levi. The intersection defining the
intertwining integral is the rectangular root group on the two
signed graded quotients. -/
theorem exists_splitFlag_adjacentPositiveRadicalIntersection {n : ℕ} (c : Fin n → ℝ)
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hgap : ∀ i : Fin n ⊕ Fin n, a ≤ w c i → w c i ≤ b → w c i = a ∨ w c i = b) :
    let Flag := @symplecticSplitFlagParabolic (Fin n) _ _
    ∃ y d : Fin n → ℝ,
      (∀ i : Fin n ⊕ Fin n, w c i = a ∨ w c i = b → w d i = a) ∧
      (∀ i j, w d i < w d j → w c i < w c j ∧ w y i < w y j) ∧
      Flag c ⊓ Flag (-c) = Flag y ⊓ Flag (-y) ∧
      ∀ g : Matrix.symplecticGroup (Fin n) ℝ,
        (∃ hx : g ∈ Flag (-c), ∃ hy : g ∈ Flag y,
          splitFlagLeviRetraction (-c) ⟨g, hx⟩ = 1 ∧ splitFlagLeviRetraction y ⟨g, hy⟩ = 1) ↔
        g ∈ (splitFlagRectangleRootHom c ha hab).range := by
  intro Flag
  obtain ⟨y, d, hmerge, hmono, heq, hrev⟩ := exists_splitFlag_adjacentPositiveGradeSwap c ha hab hgap
  refine ⟨y, d, hmerge, hmono, splitFlagLevi_eq_of_equal_grades c y heq, ?_⟩
  intro g
  rw [splitFlag_oppositeRadical_inter_radical_iff_support]
  simp_rw [hrev]
  rw [splitFlag_symplectic_rectangle_iff c ha hab g]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨Multiplicative.ofAdd u, Subtype.ext hu.symm⟩
  · rintro ⟨u, rfl⟩
    exact ⟨u.toAdd, rfl⟩

/-- Reflecting a grade adjacent to zero preserves the graded Levi. Its
common coarsening with the original flag merges that grade, its negative,
and zero. The intersecting radicals have support on the three resulting
strict comparisons. -/
theorem exists_splitFlag_endGradeReflection {n : ℕ} (c : Fin n → ℝ) {a : ℝ}
    (ha : 0 < a)
    (hgap : ∀ i : Fin n ⊕ Fin n, -a ≤ w c i → w c i ≤ a →
      w c i = -a ∨ w c i = 0 ∨ w c i = a) :
    ∃ y d : Fin n → ℝ,
      (∀ i : Fin n ⊕ Fin n, -a ≤ w c i → w c i ≤ a → w d i = 0) ∧
      (∀ i j : Fin n ⊕ Fin n, w d i < w d j → w c i < w c j ∧ w y i < w y j) ∧
      (∀ i j : Fin n ⊕ Fin n, w y i = w y j ↔ w c i = w c j) ∧
      ∀ i j : Fin n ⊕ Fin n, (w c i < w c j ∧ w y j < w y i) ↔
        (w c i = -a ∧ w c j = 0) ∨ (w c i = 0 ∧ w c j = a) ∨ (w c i = -a ∧ w c j = a) := by
  let D (t : ℝ) := if -a ≤ t ∧ t ≤ a then 0 else t
  let E (t : ℝ) := if t = a ∨ t = -a then -t else t
  have hDodd (t : ℝ) : D (-t) = -D t := by
    unfold D
    split_ifs <;> grind
  have hDmono : Monotone D := by
    intro s t h
    unfold D
    split_ifs <;> grind
  have hEodd (t : ℝ) : E (-t) = -E t := by
    unfold E
    split_ifs <;> grind
  have hEa : E a = -a := if_pos (Or.inl rfl)
  have hEneg : E (-a) = a := by rw [hEodd, hEa, neg_neg]
  have hE0 : E 0 = 0 := if_neg (by rintro (h | h) <;> linarith)
  have hEinv : Function.Involutive E := by
    intro u
    by_cases h : u = a ∨ u = -a
    · rcases h with rfl | rfl
      · rw [hEa, hEneg]
      · rw [hEneg, hEa]
    · rw [show E u = u from if_neg h, show E u = u from if_neg h]
  have hDE (t : ℝ) : D (E t) = D t := by
    by_cases h : t = a ∨ t = -a
    · have hneg : -a ≤ a := by linarith
      rcases h with ht | ht
      · subst t
        rw [hEa, show D a = 0 from if_pos ⟨hneg, le_rfl⟩,
          show D (-a) = 0 from if_pos ⟨le_rfl, hneg⟩]
      · subst t
        rw [hEneg, show D a = 0 from if_pos ⟨hneg, le_rfl⟩,
          show D (-a) = 0 from if_pos ⟨le_rfl, hneg⟩]
    · rw [show E t = t from if_neg h]
  let y := E ∘ c
  let d := D ∘ c
  have hy (i : Fin n ⊕ Fin n) : w y i = E (w c i) := by
    cases i with
    | inl i => rfl
    | inr i => exact (hEodd (c i)).symm
  have hd (i : Fin n ⊕ Fin n) : w d i = D (w c i) := by
    cases i with
    | inl i => rfl
    | inr i => exact (hDodd (c i)).symm
  have hdy (i : Fin n ⊕ Fin n) : w d i = D (w y i) := (hd i).trans (by rw [hy, hDE])
  refine ⟨y, d, ?_, ?_, fun i j ↦ by rw [hy, hy, hEinv.injective.eq_iff], ?_⟩
  · intro i h₁ h₂
    exact (hd i).trans (if_pos ⟨h₁, h₂⟩)
  · intro i j h
    exact ⟨lt_of_not_ge (fun h' ↦ (not_lt_of_ge (hDmono h')) (by simpa only [hd] using h)),
      lt_of_not_ge (fun h' ↦ (not_lt_of_ge (hDmono h')) (by simpa only [hdy] using h))⟩
  · intro i j
    constructor
    · rintro ⟨h, h'⟩
      have he : D (w c i) = D (w c j) := by
        apply le_antisymm (hDmono h.le)
        rw [← hd, ← hd, hdy, hdy]
        exact hDmono h'.le
      have hwindow : (-a ≤ w c i ∧ w c i ≤ a) ∧ (-a ≤ w c j ∧ w c j ≤ a) := by
        unfold D at he
        split_ifs at he <;> grind
      rcases hgap i hwindow.1.1 hwindow.1.2 with hi | hi | hi <;>
        rcases hgap j hwindow.2.1 hwindow.2.2 with hj | hj | hj <;>
        first
        | exact Or.inl ⟨hi, hj⟩
        | exact Or.inr (Or.inl ⟨hi, hj⟩)
        | exact Or.inr (Or.inr ⟨hi, hj⟩)
        | exfalso; linarith
    · rintro (⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩) <;>
        rw [hy, hy, hi, hj] <;> simp only [hEa, hEneg, hE0] <;> constructor <;> linarith

/-- At the end adjacent to zero, the associated flag parabolics have
the same Levi. In their intertwining integral the nonzero entries
away from the identity are confined to the reflected nonzero grades and the
zero-grade symplectic factor. -/
theorem exists_splitFlag_adjacentEndRadicalIntersection {n : ℕ} (c : Fin n → ℝ) {a : ℝ}
    (ha : 0 < a)
    (hgap : ∀ i : Fin n ⊕ Fin n, -a ≤ w c i → w c i ≤ a →
      w c i = -a ∨ w c i = 0 ∨ w c i = a) :
    let Flag := @symplecticSplitFlagParabolic (Fin n) _ _
    ∃ y d : Fin n → ℝ,
      (∀ i : Fin n ⊕ Fin n, -a ≤ w c i → w c i ≤ a → w d i = 0) ∧
      (∀ i j, w d i < w d j → w c i < w c j ∧ w y i < w y j) ∧
      Flag c ⊓ Flag (-c) = Flag y ⊓ Flag (-y) ∧
      ∀ g : Matrix.symplecticGroup (Fin n) ℝ,
        (∃ hx : g ∈ Flag (-c), ∃ hy : g ∈ Flag y,
          splitFlagLeviRetraction (-c) ⟨g, hx⟩ = 1 ∧ splitFlagLeviRetraction y ⟨g, hy⟩ = 1) ↔
        ∀ i j, (g.val - 1) i j ≠ 0 →
          (w c i = -a ∧ w c j = 0) ∨ (w c i = 0 ∧ w c j = a) ∨ (w c i = -a ∧ w c j = a) := by
  intro Flag
  obtain ⟨y, d, htie, hmono, heq, hrev⟩ := exists_splitFlag_endGradeReflection c ha hgap
  refine ⟨y, d, htie, hmono, splitFlagLevi_eq_of_equal_grades c y heq, ?_⟩
  intro g
  rw [splitFlag_oppositeRadical_inter_radical_iff_support]
  simp_rw [hrev]

/-- The half adjoint trace on two adjacent positive singleton grades is one.
The grading need not be nonnegative on the chosen half of the defining axes. -/
private theorem twoLineParabolic_halfTrace_adjacent (c : I → ℝ) (p q : Ax)
    (hpq : Sum.elim id id p ≠ Sum.elim id id q)
    (hq : 0 < w c q) (hqp : w c q < w c p)
    (hadj : ∀ i, w c q ≤ w c i → w c i ≤ w c p → i = q ∨ i = p)
    (H : lemma47SplitParabolicMatrixLie (S := ℝ) c)
    (hH : H.val.val = Matrix.diagonal (twoLineCorootWeight p q)) :
    LinearMap.trace ℝ _ (LieAlgebra.ad ℝ _ H) / 2 = 1 := by
  obtain ⟨d, hm, hmono, hnew⟩ := exists_twoLine_adjacentGradeMerge c p q hq hqp hadj
  rw [twoLineParabolic_trace_ad_coroot c d p q hpq hqp hm hmono hnew H hH]
  norm_num

end Symplectic

section Wall

local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

variable {Z J : Type} {n : ℕ} [DecidableEq J]
  (I : J → Type) (e : Z ⊕ Sigma I ≃ Fin n) (d : J → ℝ)
  (p q : J) (hpq : p ≠ q) (f : Fin 2 ≃ I p ⊕ I q)

local notation "grades" => lemma47SplitAxis I e d
local notation "ax" => realSplitTwoLineWallAxes I e p q hpq f
local notation "D" => realSplitTwoLineWallCoroot I e d p q hpq f

/-- The defining axes of the two active lines after their signs have
been chosen in the wall Levi. -/
def realSplitTwoLineWallSignedAxis (k : Fin 2) : Fin n ⊕ Fin n :=
  if grades (ax k) < 0 then .inr (ax k) else .inl (ax k)

local notation "u" => realSplitTwoLineWallSignedAxis I e d p q hpq f

/-- The grade of a signed active axis is its original grade with the
sign chosen in the wall Levi. -/
theorem realSplitTwoLineWallSignedAxis_grade (x : Fin n → ℝ) (k : Fin 2) :
    w x (u k) = if decide (grades (ax k) < 0) then -x (ax k) else x (ax k) := by
  by_cases h : grades (ax k) < 0 <;> simp [realSplitTwoLineWallSignedAxis, h,
    OrdinaryInduction.splitDiagonalWeights]

private theorem realSplitTwoLineWallSignedAxis_base (k : Fin 2) :
    Sum.elim id id (u k) = ax k := by
  unfold realSplitTwoLineWallSignedAxis
  split <;> rfl

private theorem realSplitTwoLineWallCoroot_weight :
    w D = twoLineCorootWeight (u 0) (u 1) := by
  have hne : ax 1 ≠ ax 0 := fun h ↦ (by decide : (1 : Fin 2) ≠ 0)
    (realSplitTwoLineWallAxes_injective I e p q hpq f h)
  funext i
  rcases i with i | i <;>
    by_cases u₀ : grades (ax 0) < 0 <;> by_cases u₁ : grades (ax 1) < 0 <;>
    simp only [OrdinaryInduction.splitDiagonalWeights, twoLineCorootWeight,
      realSplitTwoLineWallSignedAxis, oppositeAxis, realSplitTwoLineWallCoroot,
      u₀, u₁, if_false, if_true,
      Sum.elim_inl, Sum.elim_inr, Algebra.algebraMap_self_apply, Sum.inl.injEq,
      Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl] <;>
    by_cases h₀ : i = ax 0 <;> by_cases h₁ : i = ax 1 <;>
    norm_num [h₀, h₁, hne, hne.symm, u₀, u₁, eq_comm]

variable (x : Fin n → ℝ)

/-- Merging the adjacent signed lines produces a coarser actual
symplectic parabolic in which the two signed grades are equal. -/
theorem realSplitTwoLineWall_existsMergedParabolic
    (x : Fin n → ℝ)
    (hq : 0 < w x (u 1)) (hqp : w x (u 1) < w x (u 0))
    (hadj : ∀ i, w x (u 1) ≤ w x i → w x i ≤ w x (u 0) → i = u 1 ∨ i = u 0) :
    ∃ y : Fin n → ℝ,
      symplecticSplitFlagParabolic x ≤ symplecticSplitFlagParabolic y ∧
      (if decide (grades (ax 1) < 0) then -y (ax 1) else y (ax 1)) =
        (if decide (grades (ax 0) < 0) then -y (ax 0) else y (ax 0)) := by
  obtain ⟨y, hm, hm', _⟩ := exists_twoLine_adjacentGradeMerge x (u 0) (u 1) hq hqp hadj
  refine ⟨y, ?_, ?_⟩
  · intro g hg i j hij
    exact hg (neg_lt_neg (hm' i j (neg_lt_neg_iff.mp hij)))
  · simpa only [realSplitTwoLineWallSignedAxis_grade] using hm

/-- The tangent of the wall coroot in the actual real matrix parabolic. -/
def realSplitTwoLineWallCorootTangent : lemma47SplitParabolicMatrixLie (S := ℝ) x := by
  refine ⟨⟨Matrix.diagonal (w D), ?_⟩, Matrix.blockTriangular_diagonal _⟩
  have h : w D = Langlands.signedDiagonalCoordinate D := by
    funext i
    cases i <;> rfl
  rw [h]
  exact diagonal_symplectic_mem D

/-- The actual real parabolic half adjoint trace on the embedded coroot
equals one at adjacent positive singleton grades. -/
theorem realSplitTwoLineWallCoroot_halfTrace
    (hq : 0 < w x (u 1)) (hqp : w x (u 1) < w x (u 0))
    (hadj : ∀ i, w x (u 1) ≤ w x i → w x i ≤ w x (u 0) → i = u 1 ∨ i = u 0) :
    let H := realSplitTwoLineWallCorootTangent I e d p q hpq f x
    LinearMap.trace ℝ _ (LieAlgebra.ad ℝ _ H) / 2 = 1 := by
  intro H
  have hne : Sum.elim id id (u 0) ≠ Sum.elim id id (u 1) := by
    rw [realSplitTwoLineWallSignedAxis_base, realSplitTwoLineWallSignedAxis_base]
    exact fun h ↦ (by decide : (0 : Fin 2) ≠ 1)
      (realSplitTwoLineWallAxes_injective I e p q hpq f h)
  apply twoLineParabolic_halfTrace_adjacent x (u 0) (u 1) hne hq hqp hadj H
  change Matrix.diagonal (w D) = _
  rw [realSplitTwoLineWallCoroot_weight]


variable [Fintype Z] [DecidableEq Z] [Fintype J]
  [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  (hd : ∀ i, d i ≠ 0) (hpqval : |d p| = |d q|)
  (he : Function.Injective (fun i : {j : J // j ≠ q} ↦ |d i.val|))

local notation "γ" => realSplitTwoLineWallDiagonalCurve I e d p q hpq hd hpqval he f x

/-- The actual Haar half-modular character along the positive coroot
differentiates to one at adjacent positive singleton grades. -/
theorem realSplitTwoLineWall_halfModular_hasDerivAt
    (T : SplitFlagSmoothScheme x)
    (hq : 0 < w x (u 1)) (hqp : w x (u 1) < w x (u 0))
    (hadj : ∀ i, w x (u 1) ≤ w x i → w x i ≤ w x (u 0) → i = u 1 ∨ i = u 0) :
    HasDerivAt (fun t : ℝ ↦ (T.halfModularCharacterReal (γ t) : ℂ)) 1 0 := by
  let H := realSplitTwoLineWallCorootTangent I e d p q hpq f x
  have htrace : LinearMap.trace ℝ _ (LieAlgebra.ad ℝ _ H) / 2 = 1 :=
    realSplitTwoLineWallCoroot_halfTrace I e d p q hpq f x hq hqp hadj
  have hcurve (t : ℝ) : (γ t).val.val = NormedSpace.exp (t • H.val.val) :=
    realSplitTwoLineWallRoot_diagonal_exp I e d p q hpq hd hpqval he f t
  simpa only [htrace, Complex.ofReal_one] using
    T.halfModularCharacterReal_hasDerivAt_matrixExp H γ hcurve

/-- The actual normalized inducing character on the positive coroot
has derivative equal to one plus the relative inducing exponent. -/
theorem realSplitTwoLineWall_normalizingCharacter_hasDerivAt
    (T : SplitFlagSmoothScheme x)
    (hq : 0 < w x (u 1)) (hqp : w x (u 1) < w x (u 0))
    (hadj : ∀ i, w x (u 1) ≤ w x i → w x i ≤ w x (u 0) → i = u 1 ∨ i = u 0)
    {L : Type} [Fintype L] (a : L → ℝ) (ν : L → ℝ)
    (i₀ i₁ : L) (ha : Function.Injective a) (ha₀ : ∀ j, 0 < a j)
    (h₀ : a i₀ = w x (u 0)) (h₁ : a i₁ = w x (u 1)) :
    HasDerivAt (fun t : ℝ ↦ ((T.halfModularCharacterReal *
      splitFlagParameterCharacter x a (fun j ↦ (ν j : ℂ))) (γ t) : ℂ))
      ((ν i₀ - ν i₁ + 1 : ℝ) : ℂ) 0 := by
  rw [realSplitTwoLineWallSignedAxis_grade] at h₀ h₁
  have hH := realSplitTwoLineWall_halfModular_hasDerivAt I e d p q hpq f x hd hpqval he T hq hqp hadj
  have hP := realSplitTwoLineWall_parameterCharacter_hasDerivAt_sub
    I e d p q hpq hd hpqval he f x a (fun j ↦ (ν j : ℂ)) i₀ i₁ ha ha₀ h₀ h₁
  have hz : γ 0 = 1 := realSplitTwoLineWallDiagonalCurve_zero I e d p q hpq hd hpqval he f x
  have hχ := hH.fun_mul hP
  simp only [hz, map_one, Units.val_one, mul_one, one_mul] at hχ
  simpa only [MonoidHom.mul_apply, Units.val_mul, Complex.ofReal_add,
    Complex.ofReal_sub, Complex.ofReal_one, add_comm] using hχ

end Wall

end ClassicalFPP.SectionFour
