import ClassicalFPP.SectionFourLemma47LieFibres
import ClassicalFPP.SectionFourLemma47RationalCompactProduct

/-! Coordinates on the positive and zero split eigenspaces. -/

noncomputable section

open Matrix LieAlgebra
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} {Z J : Type}
  (I : J → Type) (e : Z ⊕ Sigma I ≃ Fin n) (d : J → ℝ) (hd : ∀ j, 0 < d j)

local notation "w" => lemma47SplitAxis I e d
local notation "L" => lemma47OriginalSplitLeviLie n w

private theorem splitAxis_inl (z : Z) : w (e (Sum.inl z)) = 0 := by
  simp [lemma47SplitAxis]

private theorem splitAxis_inr (j : J) (i : I j) :
    w (e (Sum.inr ⟨j, i⟩)) = d j := by
  simp [lemma47SplitAxis]

/-- The eigenspace of any positive split value is indexed by the axes
of its assigned general linear block. -/
def lemma47PositiveSplitFibreEquiv (he : Function.Injective d) (j : J) :
    I j ≃ lemma47SplitFibre w (d j) := by
  let f (u : I j) : lemma47SplitFibre w (d j) :=
    ⟨.inl (e (.inr ⟨j, u⟩)), splitAxis_inr I e d j u⟩
  apply Equiv.ofBijective f
  constructor
  · intro u v h
    have h' := e.injective (Sum.inl.inj (congrArg Subtype.val h))
    exact eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h')).2
  · rintro ⟨i | i, hi⟩
    · obtain ⟨z | ⟨k, u⟩, rfl⟩ := e.surjective i
      · change w (e (.inl z)) = d j at hi
        rw [splitAxis_inl] at hi
        exact ((ne_of_gt (hd j)) hi.symm).elim
      · change w (e (.inr ⟨k, u⟩)) = d j at hi
        rw [splitAxis_inr] at hi
        have hk := he hi
        subst k
        exact ⟨u, rfl⟩
    · obtain ⟨z | ⟨k, u⟩, rfl⟩ := e.surjective i
      · change -w (e (.inl z)) = d j at hi
        rw [splitAxis_inl, neg_zero] at hi
        exact ((ne_of_gt (hd j)) hi.symm).elim
      · change -w (e (.inr ⟨k, u⟩)) = d j at hi
        rw [splitAxis_inr] at hi
        linarith [hd j, hd k]

/-- The zero split eigenspace has both copies of the residual axes. -/
def lemma47ZeroSplitFibreEquiv : (Z ⊕ Z) ≃ lemma47SplitFibre w 0 := by
  let f (u : Z ⊕ Z) : lemma47SplitFibre w 0 :=
    u.elim (fun z ↦ ⟨.inl (e (.inl z)), splitAxis_inl I e d z⟩)
      (fun z ↦ ⟨.inr (e (.inl z)), by
        change -w (e (.inl z)) = 0
        rw [splitAxis_inl, neg_zero]⟩)
  apply Equiv.ofBijective f
  constructor
  · rintro (z | z) (z' | z') h
    · exact congrArg Sum.inl (Sum.inl.inj (e.injective (Sum.inl.inj (congrArg Subtype.val h))))
    · exact (Sum.inl_ne_inr (congrArg Subtype.val h)).elim
    · exact (Sum.inr_ne_inl (congrArg Subtype.val h)).elim
    · exact congrArg Sum.inr (Sum.inl.inj (e.injective (Sum.inr.inj (congrArg Subtype.val h))))
  · rintro ⟨i | i, hi⟩
    · obtain ⟨z | ⟨k, u⟩, rfl⟩ := e.surjective i
      · exact ⟨.inl z, rfl⟩
      · change w (e (.inr ⟨k, u⟩)) = 0 at hi
        rw [splitAxis_inr] at hi
        exact ((ne_of_gt (hd k)) hi).elim
    · obtain ⟨z | ⟨k, u⟩, rfl⟩ := e.surjective i
      · exact ⟨.inr z, rfl⟩
      · change -w (e (.inr ⟨k, u⟩)) = 0 at hi
        rw [splitAxis_inr] at hi
        linarith [hd k]

variable [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]

/-- The general linear action of the actual Levi on a positive split
factor, in its assigned matrix coordinates. -/
def lemma47SplitPositiveLieProjection (he : Function.Injective d) (j : J) :
    L →ₗ⁅ℂ⁆ Matrix (I j) (I j) ℂ :=
  (Matrix.reindexAlgEquiv ℂ ℂ
    (lemma47PositiveSplitFibreEquiv I e d hd he j).symm).toAlgHom.toLieHom.comp
      (lemma47SplitFibreLieHom w (d j))


section ResidualLie

variable [Fintype Z] [DecidableEq Z]

local notation "a" => OrdinaryInduction.splitDiagonalWeights (R := ℝ) w
local notation "j0" => lemma47ZeroSplitFibreEquiv I e d hd
local notation "J0" => Matrix.J (Fin n) ℂ
local notation "E0" => Matrix.reindexAlgEquiv ℂ ℂ (j0).symm

set_option linter.unusedSectionVars false in
private theorem residualForm_support (i : Fin n ⊕ Fin n) (hi : a i = 0)
    (j : Fin n ⊕ Fin n) (hj : a j ≠ 0) : J0 i j = 0 := by
  rcases i with i | i <;> rcases j with j | j
  · rfl
  · have ne : i ≠ j := by
      intro he
      subst j
      apply hj
      change -w i = 0
      change w i = 0 at hi
      rw [hi, neg_zero]
    simp [Matrix.J, Matrix.fromBlocks, ne]
  · have ne : i ≠ j := by
      intro he
      subst j
      apply hj
      change w i = 0
      change -w i = 0 at hi
      exact neg_eq_zero.mp hi
    simp [Matrix.J, Matrix.fromBlocks, ne]
  · rfl

private theorem residualForm :
    (E0) ((J0).submatrix (Subtype.val : lemma47SplitFibre w 0 → Fin n ⊕ Fin n) Subtype.val) =
      Matrix.J Z ℂ := by
  ext (u | u) (v | v)
  · rfl
  · change -(1 : Matrix (Fin n) (Fin n) ℂ) (e (.inl u)) (e (.inl v)) =
      -(1 : Matrix Z Z ℂ) u v
    simp only [Matrix.one_apply, e.injective.eq_iff, Sum.inl.injEq]
  · change (1 : Matrix (Fin n) (Fin n) ℂ) (e (.inl u)) (e (.inl v)) =
      (1 : Matrix Z Z ℂ) u v
    simp only [Matrix.one_apply, e.injective.eq_iff, Sum.inl.injEq]
  · rfl

private theorem zeroSplitProjection_symplectic (x : L) :
    (E0) (lemma47SplitFibreLieHom w 0 x) ∈ LieAlgebra.Symplectic.sp Z ℂ := by
  let v := symplecticComplexification (I := Fin n) x.val
  let M := v.val
  let q : lemma47SplitFibre w 0 → Fin n ⊕ Fin n := Subtype.val
  have hJ : M.transpose * J0 = J0 * (-M) := by
    have hM := v.property
    change M ∈ skewAdjointMatricesLieSubalgebra J0 at hM
    rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule] at hM
    exact hM
  have hs := (mem_lemma47SplitLeviMatrixLie w v).mp x.property
  have ht := congrArg (fun X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ ↦ X.submatrix q q) hJ
  rw [splitFibre_submatrix_mul a 0 M.transpose J0 (fun i j hij ↦ hs j i hij.symm),
    splitFibre_submatrix_mul_of_row_support a 0 J0 (-M) (residualForm_support I e d)] at ht
  change (M.submatrix q q).transpose * (J0).submatrix q q =
    (J0).submatrix q q * (-(M.submatrix q q)) at ht
  have hh := congrArg (E0) ht
  rw [map_mul, map_mul, map_neg, residualForm I e d hd] at hh
  change (E0) (M.submatrix q q) ∈ skewAdjointMatricesLieSubalgebra (Matrix.J Z ℂ)
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  exact hh

/-- The original symplectic Lie algebra of the residual factor is the
restriction of the split Levi action to the zero eigenspace. -/
def lemma47SplitResidualLieProjection : L →ₗ⁅ℂ⁆ LieAlgebra.Symplectic.sp Z ℂ := by
  let h := (E0).toAlgHom.toLieHom.comp (lemma47SplitFibreLieHom w 0)
  exact
    { toLinearMap := h.toLinearMap.codRestrict _ (zeroSplitProjection_symplectic I e d hd)
      map_lie' := fun {x y} ↦ Subtype.ext (h.map_lie x y) }

end ResidualLie

end ClassicalFPP.SectionFour
