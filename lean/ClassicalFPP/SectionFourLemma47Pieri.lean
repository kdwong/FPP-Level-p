import ClassicalFPP.SectionFourMatrixTensorOccurrence
import ClassicalFPP.SectionFourTransfer

/-! The bound from Pieri used in Lemma 4.7. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ}
local notation "I" => Fin (n + 1)
local notation "M" => Matrix I I ℂ
local notation "W" => symmetricMatrices I
local instance : LieRingModule M W := LieRingModule.compLieHom W symmetricMatrixLieHom
local instance : LieModule ℂ M W := LieModule.compLieHom W symmetricMatrixLieHom

private theorem symmetricMatrix_bracket_entry (X : M) (B : W) (i j : I) :
    (⁅X, B⁆ : W).val i j = (X * B.val + B.val * X.transpose) i j := by
  exact congrArg (fun Y : M ↦ Y i j) (symmetricMatrixAction_val X B)

/-- A highest vector in the symmetric-square tensor product gives a
nonzero symmetric matrix of weight `ν-μ` annihilated by the simple
raising operators at the flat walls of `μ`. -/
theorem symmetricSquare_highestWeight_matrix_complex
    {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule M V] [LieModule ℂ M V]
    [FiniteDimensional ℂ V] [LieModule.IsIrreducible ℂ M V]
    (μ : I → ℤ) (ν : I → ℂ) (hμ : Antitone μ)
    (v : V) (hv : v ≠ 0)
    (hvD : ∀ H : matrixDiagonalLie (n + 1),
      ⁅(H : M), v⁆ = matrixRowWeight (n + 1) (fun i ↦ (μ i : ℂ)) H • v)
    (hvE : ∀ i j : I, i < j → ⁅Matrix.single i j (1 : ℂ), v⁆ = 0)
    (t : V ⊗[ℂ] W) (ht : IsHighestWeightVector (matrixDiagonalLie (n + 1))
      (matrixUpperStrictLie (n + 1)) (matrixRowWeight (n + 1) ν) t) :
    ∃ B : W, B ≠ 0 ∧
      (∀ l : I, symmetricMatrixAction (Matrix.single l l 1) B =
        (ν l - (μ l : ℂ)) • B) ∧
      ∀ l : Fin n, μ l.castSucc = μ l.succ →
        symmetricMatrixAction (Matrix.single l.castSucc l.succ 1) B = 0 := by
  let a : I → ℝ := fun i ↦ (μ i : ℝ)
  let m : Fin n → ℕ := fun i ↦ (μ i.castSucc - μ i.succ).toNat
  have ha : Antitone a := fun i j hij ↦ by
    change (μ j : ℝ) ≤ (μ i : ℝ)
    exact_mod_cast hμ hij
  have hm (i : Fin n) : a i.castSucc - a i.succ = (m i : ℝ) := by
    have hi := Int.toNat_of_nonneg (sub_nonneg.mpr (hμ i.castSucc_lt_succ.le))
    change (μ i.castSucc : ℝ) - (μ i.succ : ℝ) = ((μ i.castSucc - μ i.succ).toNat : ℝ)
    exact_mod_cast hi.symm
  obtain ⟨φ, _, hφD, hgen, eφ, heφ⟩ := matrix_positive_dual_presentation a ha m hm v hv
    (by simpa [a] using hvD) hvE
  let e := ClassicalFPP.SectionFive.tensorDualHomLieEquiv (g := M) («M» := V) (E := W)
  let f := e t
  have hcov (X : M) (hX : X ∈ matrixUpperStrictLie (n + 1)) : ⁅X, f⁆ = 0 := by
    have he : e ⁅X, t⁆ = ⁅X, f⁆ := e.toLieModuleHom.map_lie X t
    rw [ht.2.2 X hX, map_zero] at he
    exact he.symm
  refine ⟨f φ, ?_, ?_, ?_⟩
  · intro hb
    have hf := ClassicalFPP.SectionFive.covariant_map_zero_of_cyclic
      (matrixUpperStrictLie (n + 1)) φ hgen f hb hcov
    exact ht.1 (e.injective (hf.trans e.map_zero.symm))
  · intro l
    let H := matrixDiagonalUnit (n + 1) l
    have htH := (LieModule.mem_weightSpace _ _).mp ht.2.1 H
    have hD : ⁅(H : M), f⁆ = (ν l : ℂ) • f := by
      have he : e ⁅(H : M), t⁆ = ⁅(H : M), f⁆ := e.toLieModuleHom.map_lie H t
      change ⁅(H : M), t⁆ = _ at htH
      rw [htH, matrixRowWeight_diagonalUnit, map_smul] at he
      exact he.symm
    have hφl : ⁅(H : M), φ⁆ = -(μ l : ℂ) • φ := by
      simpa [H, a, matrixRowWeight_diagonalUnit] using hφD H
    have he := congrArg (fun F : Module.Dual ℂ V →ₗ[ℂ] W ↦ F φ) hD
    simp only [LieHom.lie_apply, hφl, map_smul, LinearMap.smul_apply] at he
    have hh : ⁅(H : M), f φ⁆ = (ν l - (μ l : ℂ)) • f φ := by
      rw [sub_smul (ν l) (μ l : ℂ) (f φ)]
      rw [sub_eq_iff_eq_add] at he
      rw [he, sub_eq_add_neg]
      congr 1
      exact neg_smul (μ l : ℂ) (f φ)
    rw [show (H : M) = Matrix.single l l 1 from matrixDiagonalUnit_coe _ _] at hh
    exact hh
  · intro l hl
    let X := matrixPositiveSimple n l
    let U := UniversalEnvelopingAlgebra ℂ (matrixUpperStrictLie (n + 1))
    have hm0 : m l = 0 := by simp [m, hl]
    let J : Submodule U U := matrixUpperPowerIdeal n m
    have hmem : (UniversalEnvelopingAlgebra.ι ℂ X : U) ∈ J := by
      apply Submodule.subset_span (R := U)
      exact ⟨l, by simp [X, hm0]⟩
    have hz : ⁅(X : M), φ⁆ = 0 := by
      have h := (Submodule.Quotient.mk_eq_zero J).mpr hmem
      have he := congrArg eφ h
      rw [map_zero] at he
      change eφ (J.mkQ (UniversalEnvelopingAlgebra.ι ℂ X)) = 0 at he
      have hm := eφ.map_smul (UniversalEnvelopingAlgebra.ι ℂ X : U) (J.mkQ 1)
      rw [← J.mkQ.map_smul, smul_eq_mul, mul_one, he, heφ] at hm
      simpa only [TauCeti.UniversalEnvelopingAlgebra.asModule_ι_smul,
        LieSubalgebra.coe_bracket_of_module] using hm.symm
    have he := congrArg (fun F : Module.Dual ℂ V →ₗ[ℂ] W ↦ F φ) (hcov X X.property)
    simp only [LieHom.lie_apply, hz, map_zero, sub_zero, LinearMap.zero_apply] at he
    exact he

/-- The symmetric-matrix highest-weight criterion with integral rows. -/
theorem symmetricSquare_highestWeight_matrix
    {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule M V] [LieModule ℂ M V]
    [FiniteDimensional ℂ V] [LieModule.IsIrreducible ℂ M V]
    (μ ν : I → ℤ) (hμ : Antitone μ)
    (v : V) (hv : v ≠ 0)
    (hvD : ∀ H : matrixDiagonalLie (n + 1),
      ⁅(H : M), v⁆ = matrixRowWeight (n + 1) (fun i ↦ (μ i : ℂ)) H • v)
    (hvE : ∀ i j : I, i < j → ⁅Matrix.single i j (1 : ℂ), v⁆ = 0)
    (t : V ⊗[ℂ] W) (ht : IsHighestWeightVector (matrixDiagonalLie (n + 1))
      (matrixUpperStrictLie (n + 1)) (matrixRowWeight (n + 1) (fun i ↦ (ν i : ℂ))) t) :
    ∃ B : W, B ≠ 0 ∧
      (∀ l : I, symmetricMatrixAction (Matrix.single l l 1) B =
        ((ν l - μ l : ℤ) : ℂ) • B) ∧
      ∀ l : Fin n, μ l.castSucc = μ l.succ →
        symmetricMatrixAction (Matrix.single l.castSucc l.succ 1) B = 0 := by
  simpa only [Int.cast_sub] using
    symmetricSquare_highestWeight_matrix_complex μ (fun i ↦ (ν i : ℂ)) hμ v hv hvD hvE t ht

/-- The diagonal weight of a nonzero symmetric matrix is the sum of the
coordinate weights at any of its nonzero entries. -/
theorem symmetricSquare_weight_entries_complex (μ ν : I → ℂ) (B : W) (hB : B ≠ 0)
    (hw : ∀ l : I, symmetricMatrixAction (Matrix.single l l 1) B =
      (ν l - μ l) • B) :
    ∃ i j : I, B.val i j ≠ 0 ∧
      ∀ l, ν l = μ l + (if l = i then 1 else 0) + (if l = j then 1 else 0) := by
  obtain ⟨i, j, hij⟩ : ∃ i j : I, B.val i j ≠ 0 := by
    by_contra! hz
    apply hB
    apply Subtype.ext
    ext i j
    exact hz i j
  refine ⟨i, j, hij, fun l ↦ ?_⟩
  have he := congrArg (fun C : W ↦ C.val i j) (hw l)
  change (⁅Matrix.single l l (1 : ℂ), B⁆ : W).val i j = _ at he
  rw [symmetricMatrix_bracket_entry] at he
  have hs : Matrix.single l l (1 : ℂ) = Matrix.diagonal (Pi.single l 1) := by
    ext x y
    by_cases h : x = y
    · subst y; simp [Matrix.single_apply, Pi.single_apply, eq_comm]
    · have h' : ¬ (l = x ∧ l = y) := fun he ↦ h (he.1.symm.trans he.2)
      simp [Matrix.diagonal_apply_ne _ h, h']
  rw [hs, Matrix.diagonal_transpose, Matrix.add_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal] at he
  change _ + _ = (ν l - μ l) * B.val i j at he
  rw [mul_comm (B.val i j), ← add_mul] at he
  have hh := (mul_left_inj' hij).mp he
  let c (x : I) : ℤ := if l = x then 1 else 0
  have hs' (x : I) : (c x : ℂ) = (Pi.single l (1 : ℂ) : I → ℂ) x := by
    by_cases h : l = x
    · subst x; simp [c]
    · simp [c, h, Ne.symm h]
  have hc : ((c i + c j : ℤ) : ℂ) = ν l - μ l := by
    rwa [Int.cast_add, hs', hs']
  rw [Int.cast_add] at hc
  have hv : ν l = μ l + (c i : ℂ) + (c j : ℂ) := by linear_combination -hc
  simpa only [c, Int.cast_ite, Int.cast_one, Int.cast_zero] using hv

/-- The occurring symmetric-square weights add two integral coordinate
weights to the source row. -/
theorem symmetricSquare_weight_entries (μ ν : I → ℤ) (B : W) (hB : B ≠ 0)
    (hw : ∀ l : I, symmetricMatrixAction (Matrix.single l l 1) B =
      ((ν l - μ l : ℤ) : ℂ) • B) :
    ∃ i j : I, B.val i j ≠ 0 ∧
      ∀ l, ν l = μ l + (if l = i then 1 else 0) + (if l = j then 1 else 0) := by
  obtain ⟨i, j, hij, h⟩ := symmetricSquare_weight_entries_complex
    (fun i ↦ (μ i : ℂ)) (fun i ↦ (ν i : ℂ)) B hB (by simpa only [Int.cast_sub] using hw)
  refine ⟨i, j, hij, fun l ↦ ?_⟩
  specialize h l
  split_ifs at h ⊢ <;> exact_mod_cast h

/-- In the positive first level with upper bound `A+1`, the sum of
two distinct highest-weight entries is at most `2*A+1`. The trace
increases by two. -/
theorem symmetricSquare_highestWeight_bounds (A : ℤ) (μ ν : I → ℤ)
    (hμ : ∀ i, μ i ≤ A) (hν : Antitone ν) (hupper : ∀ i, ν i ≤ A + 1)
    (B : W) (hB : B ≠ 0)
    (hw : ∀ l : I, symmetricMatrixAction (Matrix.single l l 1) B =
      ((ν l - μ l : ℤ) : ℂ) • B)
    (hflat : ∀ l : Fin n, μ l.castSucc = μ l.succ →
      symmetricMatrixAction (Matrix.single l.castSucc l.succ 1) B = 0) :
    (∑ l, ν l) = (∑ l, μ l) + 2 ∧
    ∀ x y, x ≠ y → ν x + ν y ≤ 2 * A + 1 := by
  obtain ⟨i, j, hij, hshift⟩ := symmetricSquare_weight_entries μ ν B hB hw
  refine ⟨?_, ?_⟩
  · simp only [hshift, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  · intro x y hxy
    by_contra! hn
    have hx := hupper x
    have hy := hupper y
    have hnx : ν x = A + 1 := by omega
    have hny : ν y = A + 1 := by omega
    have hnpos : 0 < n := by
      by_contra! h
      have he : n = 0 := by omega
      subst n
      exact hxy (Fin.ext (by have := x.isLt; have := y.isLt; omega))
    let l : Fin n := ⟨0, hnpos⟩
    let u := l.castSucc
    let w := l.succ
    have huw : u ≠ w := l.castSucc_lt_succ.ne
    have hwu : w ≤ x ∨ w ≤ y := by
      by_contra! h
      apply hxy
      apply Fin.ext
      change x.val < 1 ∧ y.val < 1 at h
      omega
    have hnw : ν w = A + 1 := by
      rcases hwu with h | h
      · have := hν h; have := hupper w; omega
      · have := hν h; have := hupper w; omega
    have hnu : ν u = A + 1 := by
      have hle : ν w ≤ ν u := hν l.castSucc_lt_succ.le
      have := hupper u
      omega
    have hsupport (z : I) (hz : ν z = A + 1) : z = i ∨ z = j := by
      by_contra! hz'
      have he := hshift z
      simp [hz'.1, hz'.2, hz] at he
      have := hμ z
      omega
    have hsym : B.val w u = B.val u w :=
      congrArg (fun C : M ↦ C u w) B.property
    have hs : (i = u ∧ j = w) ∨ (i = w ∧ j = u) := by
      rcases hsupport u hnu with h | h <;> rcases hsupport w hnw with k | k
      · exact (huw (h.trans k.symm)).elim
      · exact Or.inl ⟨h.symm, k.symm⟩
      · exact Or.inr ⟨k.symm, h.symm⟩
      · exact (huw (h.trans k.symm)).elim
    have hμeq : μ u = μ w := by
      have hu := hshift u
      have hw' := hshift w
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [huw, Ne.symm huw, hnu, hnw] at hu hw' <;> omega
    have hentry : B.val u w ≠ 0 := by
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hij
      · rwa [← hsym]
    have he := congrArg (fun C : W ↦ C.val u u) (hflat l hμeq)
    change (⁅Matrix.single u w (1 : ℂ), B⁆ : W).val u u = 0 at he
    rw [symmetricMatrix_bracket_entry, Matrix.add_apply, Matrix.transpose_single,
      Matrix.single_mul_apply_same, Matrix.mul_single_apply_same, one_mul, mul_one, hsym] at he
    exact hentry (by linear_combination he / 2)

/-- The weight and flat-wall equations give the horizontal strip of the
upper symmetric-square tensor product. -/
theorem symmetricSquare_highestWeight_horizontalStrip (μ ν : I → ℤ)
    (hμ : Antitone μ) (hν : Antitone ν) (B : W) (hB : B ≠ 0)
    (hw : ∀ l : I, symmetricMatrixAction (Matrix.single l l 1) B =
      ((ν l - μ l : ℤ) : ℂ) • B)
    (hflat : ∀ l : Fin n, μ l.castSucc = μ l.succ →
      symmetricMatrixAction (Matrix.single l.castSucc l.succ 1) B = 0) :
    IsHorizontalTwoStrip μ ν := by
  obtain ⟨i, j, hentry, hshift⟩ := symmetricSquare_weight_entries μ ν B hB hw
  have hd (l : I) : ν l - μ l = (if l = i then 1 else 0) + (if l = j then 1 else 0) := by
    rw [hshift l]
    ring
  refine ⟨hμ, hν, fun l ↦ by have h := hd l; split_ifs at h <;> omega, ?_, ?_⟩
  · simp only [hd, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    norm_num
  · intro a b hab
    by_contra! hz
    have hb : μ b ≤ μ a := hμ hab.le
    have hge : ν b ≤ ν a := hν hab.le
    have hchanged (l : I) (hal : a ≤ l) (hlb : l ≤ b) : l = i ∨ l = j := by
      by_contra! hn
      have h₁ := hμ hal
      have h₂ := hν hlb
      have hh := hshift l
      simp [hn.1, hn.2] at hh
      omega
    have hrows : (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by
      rcases hchanged a le_rfl hab.le with ha | ha <;>
        rcases hchanged b hab.le le_rfl with hb' | hb'
      · exact (hab.ne (ha.trans hb'.symm)).elim
      · exact Or.inl ⟨ha, hb'⟩
      · exact Or.inr ⟨ha, hb'⟩
      · exact (hab.ne (ha.trans hb'.symm)).elim
    have hnext : b.val = a.val + 1 := by
      by_contra hn
      let c : I := ⟨a.val + 1, by have := b.isLt; change a.val < b.val at hab; omega⟩
      have hac : a < c := Nat.lt_succ_self _
      have hcb : c < b := by change a.val + 1 < b.val; change a.val < b.val at hab; omega
      rcases hrows with ⟨ha, hc⟩ | ⟨ha, hc⟩
      · exact (hchanged c hac.le hcb.le).elim
          (fun h ↦ hac.ne (ha.trans h.symm)) (fun h ↦ hcb.ne (h.trans hc.symm))
      · exact (hchanged c hac.le hcb.le).elim
          (fun h ↦ hcb.ne (h.trans hc.symm)) (fun h ↦ hac.ne (ha.trans h.symm))
    have hflat' : μ a = μ b := by
      have h := hshift b
      rcases hrows with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [hab.ne, hab.ne.symm] at h <;> omega
    let q : Fin n := ⟨a.val, by have := b.isLt; omega⟩
    have hqa : q.castSucc = a := Fin.ext rfl
    have hqb : q.succ = b := Fin.ext hnext.symm
    have hzero := hflat q (by rw [hqa, hqb]; exact hflat')
    rw [hqa, hqb] at hzero
    have hBsym : B.val b a = B.val a b := congrArg (fun T : M ↦ T a b) B.property
    have hv := congrArg (fun T : W ↦ T.val a a) hzero
    rw [symmetricMatrixAction_val, Matrix.transpose_single, Matrix.add_apply,
      Matrix.single_mul_apply_same, Matrix.mul_single_apply_same, one_mul, mul_one, hBsym] at hv
    change B.val a b + B.val a b = (0 : ℂ) at hv
    have hBzero : B.val a b = 0 := by linear_combination hv / 2
    rcases hrows with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hentry hBzero
    · exact hentry (hBsym.trans hBzero)

end ClassicalFPP.SectionFour

