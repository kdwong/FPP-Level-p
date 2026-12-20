import ClassicalFPP.SectionFourCentralOrdinaryCompactPoints
import ClassicalFPP.SectionFourLemma47CompactKernel
import ClassicalFPP.SectionFourCentralOrdinaryCompactPair

/-! The original compact stabilizer and the stabilizer of the diagonal
split element are related by real orthogonal symplectic conjugation. -/

noncomputable section

open Matrix TauCeti.GeneralLinear Langlands.ClassicalAndExceptionalGroups Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n : ℕ}

local notation "Idx" => Fin n ⊕ Fin n

private theorem orthogonal_inverse
    {S : Type} [CommRing S]
    {C E : Matrix Idx Idx S} (h : C * E = 1) (hC : C.transpose * C = 1) :
    E = C.transpose := by
  calc
    E = 1 * E := (Matrix.one_mul _).symm
    _ = (C.transpose * C) * E := by rw [hC]
    _ = C.transpose := by rw [Matrix.mul_assoc, h, Matrix.mul_one]

/-- Orthogonal symplectic conjugation preserves the two defining forms
and transports commutation with the split element. -/
private theorem compact_conjugation
    {S : Type} [CommRing S] {C E U V : Matrix Idx Idx S}
    (hC : C ∈ Matrix.symplecticGroup (Fin n) S) (hE : E ∈ Matrix.symplecticGroup (Fin n) S)
    (hCE : C * E = 1) (hEC : E * C = 1) (hCt : C.transpose * C = 1) :
    U ∈ Matrix.symplecticGroup (Fin n) S ∧ U.transpose * U = 1 ∧ Commute U V →
      C * U * E ∈ Matrix.symplecticGroup (Fin n) S ∧
        (C * U * E).transpose * (C * U * E) = 1 ∧
        Commute (C * U * E) (C * V * E) := by
  rintro ⟨hU, hUt, hUV⟩
  have hEt : E.transpose * E = 1 := by
    rw [show E.transpose = C by rw [orthogonal_inverse hCE hCt, Matrix.transpose_transpose], hCE]
  refine ⟨(Matrix.symplecticGroup _ _).mul_mem
    ((Matrix.symplecticGroup _ _).mul_mem hC hU) hE, ?_, ?_⟩
  · have h₁ := (Matrix.mem_orthogonalGroup_iff' _ _).mpr hCt
    have h₂ := (Matrix.mem_orthogonalGroup_iff' _ _).mpr hUt
    have h₃ := (Matrix.mem_orthogonalGroup_iff' _ _).mpr hEt
    exact (Matrix.mem_orthogonalGroup_iff' _ _).mp
      ((Matrix.orthogonalGroup _ _).mul_mem ((Matrix.orthogonalGroup _ _).mul_mem h₁ h₂) h₃)
  · have hmul (Y Z : Matrix Idx Idx S) : (C * Y * E) * (C * Z * E) = C * (Y * Z) * E := by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc E C, hEC, Matrix.one_mul]
    exact (hmul U V).trans ((congrArg (fun x ↦ C * x * E) hUV.eq).trans (hmul V U).symm)

variable (s : ℕ) (hs : 2 * s ≤ n)

/-- In the paired real symplectic frame, the regular split element is
the split diagonal whose entries are the prescribed central coefficients. -/
theorem centralRegularRealSplit_eq_conjugate :
    (centralRegularRealSplit s hs).val =
      (centralRealCartanChange s hs).val *
        (lemma47OriginalSplitElement (centralRegularSplitCoefficient s hs)).val *
        ((centralRealCartanChange s hs)⁻¹).val := by
  have h := centralRealCartanChange_split s hs (centralRegularSplitFunction s hs).val
    (centralRegularSplitFunction s hs).property
  have hd :
      RealMixedCartan.splitDiagonal (Matrix.diagonal (centralRegularSplitFunction s hs).val) =
        (lemma47OriginalSplitElement (centralRegularSplitCoefficient s hs)).val := by
    change RealMixedCartan.splitDiagonal (Matrix.diagonal (centralRegularSplitFunction s hs).val) =
      Matrix.diagonal (OrdinaryInduction.splitDiagonalWeights (R := ℝ) (centralRegularSplitCoefficient s hs))
    ext (i | i) (j | j) <;> simp [RealMixedCartan.splitDiagonal, Matrix.fromBlocks,
      centralRegularSplitFunction, OrdinaryInduction.splitDiagonalWeights, Matrix.diagonal_apply]
  rw [hd] at h
  exact h.symm

local notation "d" => centralRegularSplitCoefficient s hs
local notation "L" => lemma47SplitCompactCoordinate d
local notation "O" => centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "C" => centralRealCartanChange s hs

private def diagonalGenericMatrix : Matrix Idx Idx L :=
  toSymplecticBlocks n L ((genericMatrix ℝ (n + n)).map
    (CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra ℝ (n + n)) (lemma47SplitCompactHopfIdeal d)).hom)

private theorem diagonalCoordinate_ext {S : Type} [CommRing S] [Algebra ℝ S]
    {p q : L →ₐ[ℝ] S}
    (h : (diagonalGenericMatrix s hs).map p = (diagonalGenericMatrix s hs).map q) : p = q := by
  let k := (CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra ℝ (n + n))
    (lemma47SplitCompactHopfIdeal d)).hom.toAlgHom
  change (toSymplecticBlocks n L ((genericMatrix ℝ (n + n)).map k)).map p =
    (toSymplecticBlocks n L ((genericMatrix ℝ (n + n)).map k)).map q at h
  rw [toSymplecticBlocks_map, toSymplecticBlocks_map] at h
  have hfull := (toSymplecticBlocks n S).injective h
  change (genericMatrix ℝ (n + n)).map (p.comp k) =
    (genericMatrix ℝ (n + n)).map (q.comp k) at hfull
  have he : p.comp k = q.comp k :=
    coordinateHopfAlgebra_algHom_ext ℝ (n + n) (by
      intro i j
      have hh := congrArg (fun X : Matrix (Fin (n + n)) (Fin (n + n)) S ↦ X i j) hfull
      simpa only [Matrix.map_apply, genericMatrix_apply] using hh)
  apply AlgHom.ext
  intro x
  obtain ⟨y, rfl⟩ := CommHopfAlgCat.mkQuotient_surjective
    (coordinateHopfAlgebra ℝ (n + n)) (lemma47SplitCompactHopfIdeal d) x
  exact AlgHom.congr_fun he y

private theorem diagonalGenericMatrix_forms :
    diagonalGenericMatrix s hs ∈ Matrix.symplecticGroup (Fin n) L ∧
      (diagonalGenericMatrix s hs).transpose * diagonalGenericMatrix s hs = 1 ∧
      Commute (diagonalGenericMatrix s hs)
        ((lemma47OriginalSplitElement d).val.map (algebraMap ℝ L)) := by
  let i : L →ₐ[ℝ] ℂ ⊗[ℝ] L := Algebra.TensorProduct.includeRight
  let _ : Module.Free ℝ L := Module.Free.of_divisionRing ..
  let _ : Module.Flat ℝ L := Module.Flat.of_free
  have hi : Function.Injective i := Algebra.TensorProduct.includeRight_injective
    (RingHom.injective (algebraMap ℝ ℂ))
  have hinj : Function.Injective (fun M : Matrix Idx Idx L ↦ M.map i) :=
    fun _ _ h ↦ Matrix.ext fun a b ↦ hi (congrArg (fun M : Matrix Idx Idx (ℂ ⊗[ℝ] L) ↦ M a b) h)
  let p := AlgHom.id ℂ (ℂ ⊗[ℝ] L)
  have hp := (lemma47SplitCompactPointsEquiv d p).property
  have hm : (lemma47SplitCompactPointsEquiv d p).val = (diagonalGenericMatrix s hs).map i := by
    rw [lemma47SplitCompactPointsEquiv_matrix]
    rfl
  rw [hm] at hp
  have hJ : (Matrix.J (Fin n) L).map i = Matrix.J (Fin n) (ℂ ⊗[ℝ] L) := by
    ext (a | a) (b | b) <;> by_cases h : a = b <;>
      simp [Matrix.J, Matrix.fromBlocks, h]
  have hD : ((lemma47OriginalSplitElement d).val.map (algebraMap ℝ L)).map i =
      (symplecticComplexification ((1 : ℂ) ⊗ₜ[ℝ] lemma47OriginalSplitElement d)).val.map
        (algebraMap ℂ (ℂ ⊗[ℝ] L)) := by
    rw [symplecticComplexification_tmul, one_smul]
    ext a b
    exact (i.commutes _).trans (IsScalarTower.algebraMap_apply ℝ ℂ _ _)
  refine ⟨SymplecticGroup.mem_iff'.mpr (hinj ?_), hinj ?_, hinj ?_⟩
  · simpa only [Matrix.map_mul, Matrix.transpose_map, hJ] using
      (SymplecticGroup.mem_iff'.mp hp.1)
  · simpa only [Matrix.map_mul, Matrix.transpose_map, Matrix.map_one i (map_zero i) (map_one i)] using
      hp.2.1
  · simpa only [Matrix.map_mul, hD] using hp.2.2.eq

private theorem compact_conjugate_forms {S : Type} [CommRing S] [Algebra ℝ S]
    (q : Matrix.symplecticGroup (Fin n) ℝ) (hq : q.val.transpose * q.val = 1)
    {U V : Matrix Idx Idx S}
    (h : U ∈ Matrix.symplecticGroup (Fin n) S ∧ U.transpose * U = 1 ∧ Commute U V) :
    let c := q.val.map (algebraMap ℝ S)
    let e := q⁻¹.val.map (algebraMap ℝ S)
    c * U * e ∈ Matrix.symplecticGroup (Fin n) S ∧
      (c * U * e).transpose * (c * U * e) = 1 ∧ Commute (c * U * e) (c * V * e) := by
  dsimp only
  let f := algebraMap ℝ S
  have hon : (1 : Matrix Idx Idx ℝ).map f = 1 := Matrix.map_one f (map_zero f) (map_one f)
  have hl := congrArg (fun z : Matrix.symplecticGroup (Fin n) ℝ ↦ z.val.map f) (mul_inv_cancel q)
  have hr := congrArg (fun z : Matrix.symplecticGroup (Fin n) ℝ ↦ z.val.map f) (inv_mul_cancel q)
  have ht := congrArg (fun M : Matrix Idx Idx ℝ ↦ M.map f) hq
  simp only [MulMemClass.coe_mul, OneMemClass.coe_one, Matrix.map_mul, hon] at hl hr
  simp only [Matrix.map_mul, Matrix.transpose_map, hon] at ht
  exact compact_conjugation (SymplecticGroup.map_mem q.property f)
    (SymplecticGroup.map_mem q⁻¹.property f) hl hr ht h

local notation "B" coefficients => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate coefficients

private theorem complexSplitForm_map {S : Type} [CommRing S] [Algebra ℂ S] (diagonal : Fin n → ℝ) :
    (symplecticComplexification ((1 : ℂ) ⊗ₜ[ℝ] lemma47OriginalSplitElement diagonal)).val.map
        (algebraMap ℂ S) = (lemma47OriginalSplitElement diagonal).val.map (algebraMap ℝ S) := by
  rw [symplecticComplexification_tmul, one_smul]
  ext i j
  exact (IsScalarTower.algebraMap_apply ℝ ℂ S _).symm

private def splitCompactConjugatePullback (x y : Fin n → ℝ)
    (q : Matrix.symplecticGroup (Fin n) ℝ) (hq : q.val.transpose * q.val = 1)
    (h : q.val * (lemma47OriginalSplitElement x).val * q⁻¹.val =
      (lemma47OriginalSplitElement y).val) : (B y) →ₐ[ℂ] (B x) := by
  let p := lemma47SplitCompactPointsEquiv x (AlgHom.id ℂ (B x))
  have hp : p.val = lemma47SplitCompactComplexGenericMatrix x := by
    dsimp only [p]
    rw [lemma47SplitCompactPointsEquiv_matrix]
    rfl
  let conditions (M : Matrix Idx Idx (B x)) : Prop :=
    M ∈ Matrix.symplecticGroup (Fin n) (B x) ∧ M.transpose * M = 1 ∧
      Commute M ((symplecticComplexification
        ((1 : ℂ) ⊗ₜ[ℝ] lemma47OriginalSplitElement x)).val.map (algebraMap ℂ (B x)))
  have hforms : conditions (lemma47SplitCompactComplexGenericMatrix x) :=
    (congrArg conditions hp).mp p.property
  have hreal : Commute (lemma47SplitCompactComplexGenericMatrix x)
      ((lemma47OriginalSplitElement x).val.map (algebraMap ℝ (B x))) :=
    (congrArg (Commute (lemma47SplitCompactComplexGenericMatrix x))
      (complexSplitForm_map (S := B x) x)).mp hforms.2.2
  have hqf := compact_conjugate_forms (S := B x) q hq ⟨hforms.1, hforms.2.1, hreal⟩
  have he := congrArg (fun M : Matrix Idx Idx ℝ ↦ M.map (algebraMap ℝ (B x))) h
  simp only [Matrix.map_mul] at he
  let U := q.val.map (algebraMap ℝ (B x)) * lemma47SplitCompactComplexGenericMatrix x *
    q⁻¹.val.map (algebraMap ℝ (B x))
  have hcomm : Commute U ((symplecticComplexification
      ((1 : ℂ) ⊗ₜ[ℝ] lemma47OriginalSplitElement y)).val.map (algebraMap ℂ (B x))) :=
    (congrArg (Commute U) (he.trans (complexSplitForm_map (S := B x) y).symm)).mp hqf.2.2
  exact (lemma47SplitCompactPointsEquiv y).symm ⟨U, hqf.1, hqf.2.1, hcomm⟩

private theorem splitCompactConjugatePullback_matrix (x y : Fin n → ℝ)
    (q : Matrix.symplecticGroup (Fin n) ℝ) (hq : q.val.transpose * q.val = 1)
    (h : q.val * (lemma47OriginalSplitElement x).val * q⁻¹.val =
      (lemma47OriginalSplitElement y).val) :
    (lemma47SplitCompactComplexGenericMatrix y).map (splitCompactConjugatePullback x y q hq h) =
      q.val.map (algebraMap ℝ (B x)) * lemma47SplitCompactComplexGenericMatrix x *
        q⁻¹.val.map (algebraMap ℝ (B x)) := by
  rw [← lemma47SplitCompactPointsEquiv_matrix]
  unfold splitCompactConjugatePullback
  rw [Equiv.apply_symm_apply]

/-- An orthogonal symplectic change of split diagonal induces an
isomorphism of the full complex compact coordinate algebras. -/
def splitCompactConjugateAlgEquiv (x y : Fin n → ℝ)
    (q : Matrix.symplecticGroup (Fin n) ℝ) (hq : q.val.transpose * q.val = 1)
    (h : q.val * (lemma47OriginalSplitElement x).val * q⁻¹.val =
      (lemma47OriginalSplitElement y).val) : (B y) ≃ₐ[ℂ] (B x) := by
  have hqi : q⁻¹.val.transpose * q⁻¹.val = 1 := by
    have he := orthogonal_inverse (congrArg Subtype.val (mul_inv_cancel q)) hq
    rw [show q⁻¹.val.transpose = q.val by rw [he, Matrix.transpose_transpose]]
    exact congrArg Subtype.val (mul_inv_cancel q)
  have h' : q⁻¹.val * (lemma47OriginalSplitElement y).val * (q⁻¹)⁻¹.val =
      (lemma47OriginalSplitElement x).val := by
    rw [← h, inv_inv]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc q⁻¹.val q.val,
      (show q⁻¹.val * q.val = 1 from congrArg Subtype.val (inv_mul_cancel q)), Matrix.one_mul, Matrix.mul_one]
  let f := splitCompactConjugatePullback x y q hq h
  let g := splitCompactConjugatePullback y x q⁻¹ hqi h'
  have hinv (u v : Fin n → ℝ) (t : Matrix.symplecticGroup (Fin n) ℝ)
      (ht : t.val.transpose * t.val = 1) (hti : t⁻¹.val.transpose * t⁻¹.val = 1)
      (huv : t.val * (lemma47OriginalSplitElement u).val * t⁻¹.val = (lemma47OriginalSplitElement v).val)
      (hvu : t⁻¹.val * (lemma47OriginalSplitElement v).val * (t⁻¹)⁻¹.val = (lemma47OriginalSplitElement u).val) :
      (splitCompactConjugatePullback v u t⁻¹ hti hvu).comp (splitCompactConjugatePullback u v t ht huv) =
        AlgHom.id ℂ (B v) := by
    let F := splitCompactConjugatePullback u v t ht huv
    let G := splitCompactConjugatePullback v u t⁻¹ hti hvu
    apply (lemma47SplitCompactPointsEquiv v).injective
    apply Subtype.ext
    rw [lemma47SplitCompactPointsEquiv_matrix, lemma47SplitCompactPointsEquiv_matrix]
    change (lemma47SplitCompactComplexGenericMatrix v).map (G ∘ F) =
      lemma47SplitCompactComplexGenericMatrix v
    rw [← Matrix.map_map, splitCompactConjugatePullback_matrix, Matrix.map_mul, Matrix.map_mul,
      splitCompactConjugatePullback_matrix]
    have hm (A : Matrix Idx Idx ℝ) :
        (A.map (algebraMap ℝ (B u))).map G = A.map (algebraMap ℝ (B v)) := by
      ext i j
      exact G.commutes (A i j)
    rw [hm, hm, inv_inv]
    have hc : t.val.map (algebraMap ℝ (B v)) * t⁻¹.val.map (algebraMap ℝ (B v)) = 1 := by
      rw [← Matrix.map_mul, show t.val * t⁻¹.val = 1 from congrArg Subtype.val (mul_inv_cancel t)]
      exact Matrix.map_one _ (map_zero _) (map_one _)
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (t.val.map (algebraMap ℝ (B v))), hc,
      Matrix.one_mul, Matrix.mul_one, Matrix.map_id]
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · simpa only [f, g, inv_inv] using
      (hinv y x (q⁻¹) hqi (by simpa only [inv_inv] using hq) h'
        (by simpa only [inv_inv] using h))
  · exact hinv x y q hq hqi h h'

private theorem cartanFrame_form {S : Type} [CommRing S] [Algebra ℝ S] :
    (C).val.map (algebraMap ℝ S) *
        ((lemma47OriginalSplitElement d).val.map (algebraMap ℝ S)) *
        ((C)⁻¹).val.map (algebraMap ℝ S) =
      (centralRegularRealSplit s hs).val.map (algebraMap ℝ S) := by
  simpa only [Matrix.map_mul] using
    congrArg (fun M : Matrix Idx Idx ℝ ↦ M.map (algebraMap ℝ S))
      (centralRegularRealSplit_eq_conjugate s hs).symm

private abbrev originalTransportMatrix : Matrix Idx Idx L :=
  (C).val.map (algebraMap ℝ L) * diagonalGenericMatrix s hs * ((C)⁻¹).val.map (algebraMap ℝ L)

private theorem originalTransportMatrix_forms :
    let X := originalTransportMatrix s hs
    let H := toSymplecticBlocks n L ((centralOriginalOrdinarySplitForm s hs).map (algebraMap ℝ L))
    X ∈ Matrix.symplecticGroup (Fin n) L ∧ X.transpose * X = 1 ∧ X * H * X.transpose = H := by
  dsimp only
  have h := compact_conjugate_forms (C) (centralRealCartanChange_orthogonal s hs)
    (diagonalGenericMatrix_forms s hs)
  dsimp only at h
  rw [cartanFrame_form s hs] at h
  rw [centralOriginalOrdinarySplitForm, ← toSymplecticBlocks_map, AlgEquiv.apply_symm_apply]
  exact ⟨h.1, h.2.1, (orthogonal_preserves_form_iff_commute _ _ h.2.1).mpr h.2.2⟩

/-- Pullback of real regular functions under conjugation from the
diagonal compact split stabilizer to the original compact split stabilizer. -/
def centralOrdinaryCompactDiagonalPullback : O →ₐ[ℝ] L :=
  let h := originalTransportMatrix_forms s hs
  centralOriginalOrdinaryCompactEval s hs (originalTransportMatrix s hs) h.1 h.2.1 h.2.2

theorem centralOrdinaryCompactDiagonalPullback_matrix :
    (centralOriginalOrdinaryGenericMatrix s hs).map (centralOrdinaryCompactDiagonalPullback s hs) =
      (C).val.map (algebraMap ℝ L) * diagonalGenericMatrix s hs *
        ((C)⁻¹).val.map (algebraMap ℝ L) :=
  let h := originalTransportMatrix_forms s hs
  centralOriginalOrdinaryCompactEval_matrix s hs (originalTransportMatrix s hs) h.1 h.2.1 h.2.2

private theorem cartanFrame_inverse_mul {S : Type} [CommRing S] [Algebra ℝ S] :
    ((C)⁻¹).val.map (algebraMap ℝ S) * (C).val.map (algebraMap ℝ S) = 1 := by
  let f := algebraMap ℝ S
  have h := congrArg (fun z : Matrix.symplecticGroup (Fin n) ℝ ↦ z.val.map f)
    (inv_mul_cancel (C))
  simpa only [MulMemClass.coe_mul, OneMemClass.coe_one, Matrix.map_mul,
    Matrix.map_one f (map_zero f) (map_one f)] using h

private theorem cartanFrame_mul_inverse {S : Type} [CommRing S] [Algebra ℝ S] :
    (C).val.map (algebraMap ℝ S) * ((C)⁻¹).val.map (algebraMap ℝ S) = 1 := by
  let f := algebraMap ℝ S
  have h := congrArg (fun z : Matrix.symplecticGroup (Fin n) ℝ ↦ z.val.map f)
    (mul_inv_cancel (C))
  simpa only [MulMemClass.coe_mul, OneMemClass.coe_one, Matrix.map_mul,
    Matrix.map_one f (map_zero f) (map_one f)] using h

private abbrev diagonalTransportMatrix : Matrix Idx Idx O :=
  ((C)⁻¹).val.map (algebraMap ℝ O) * centralOriginalOrdinaryGenericMatrix s hs *
    (C).val.map (algebraMap ℝ O)

private theorem diagonalTransportMatrix_forms :
    let X := diagonalTransportMatrix s hs
    let H := toSymplecticBlocks n O ((lemma47SplitForm d).map (algebraMap ℝ O))
    X ∈ Matrix.symplecticGroup (Fin n) O ∧ X.transpose * X = 1 ∧ X * H * X.transpose = H := by
  dsimp only
  have hCt : ((C)⁻¹).val.transpose * ((C)⁻¹).val = 1 := by
    have hl := congrArg Subtype.val (mul_inv_cancel (C))
    have ht := orthogonal_inverse hl (centralRealCartanChange_orthogonal s hs)
    rw [show ((C)⁻¹).val.transpose = (C).val by rw [ht, Matrix.transpose_transpose]]
    exact hl
  have h := compact_conjugate_forms ((C)⁻¹) hCt
    ⟨SymplecticGroup.mem_iff'.mpr (centralOriginalOrdinaryGenericMatrix_symplectic s hs),
      centralOriginalOrdinaryGenericMatrix_orthogonal s hs, centralOriginalOrdinaryGenericMatrix_commute_split s hs⟩
  dsimp only at h
  rw [inv_inv] at h
  have hf : ((C)⁻¹).val.map (algebraMap ℝ O) *
      (centralRegularRealSplit s hs).val.map (algebraMap ℝ O) * (C).val.map (algebraMap ℝ O) =
        (lemma47OriginalSplitElement d).val.map (algebraMap ℝ O) := by
    rw [← cartanFrame_form s hs]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (((C)⁻¹).val.map (algebraMap ℝ O)),
      cartanFrame_inverse_mul s hs, Matrix.one_mul, Matrix.mul_one]
  rw [hf] at h
  rw [lemma47SplitForm, ← toSymplecticBlocks_map, AlgEquiv.apply_symm_apply]
  exact ⟨h.1, h.2.1, (orthogonal_preserves_form_iff_commute _ _ h.2.1).mpr h.2.2⟩

private def diagonalCompactOriginalPullback : L →ₐ[ℝ] O :=
  let h := diagonalTransportMatrix_forms s hs
  lemma47SplitCompactEval d (diagonalTransportMatrix s hs) h.1 h.2.1 h.2.2

private theorem diagonalCompactOriginalPullback_matrix :
    (diagonalGenericMatrix s hs).map (diagonalCompactOriginalPullback s hs) =
      ((C)⁻¹).val.map (algebraMap ℝ O) * centralOriginalOrdinaryGenericMatrix s hs *
        (C).val.map (algebraMap ℝ O) :=
  let h := diagonalTransportMatrix_forms s hs
  lemma47SplitCompactEval_matrix d (diagonalTransportMatrix s hs) h.1 h.2.1 h.2.2

/-- Orthogonal symplectic change of frame identifies the full two compact
stabilizers, including their disconnected components. -/
def centralOrdinaryCompactDiagonalEquiv : O ≃ₐ[ℝ] L := by
  let f := centralOrdinaryCompactDiagonalPullback s hs
  let g := diagonalCompactOriginalPullback s hs
  have he : g.comp f = AlgHom.id ℝ O := by
    apply centralOriginalOrdinaryCompactCoordinate_ext s hs O
    change (centralOriginalOrdinaryGenericMatrix s hs).map (g.comp f) =
      (centralOriginalOrdinaryGenericMatrix s hs).map (AlgHom.id ℝ O)
    change (centralOriginalOrdinaryGenericMatrix s hs).map (g ∘ f) = centralOriginalOrdinaryGenericMatrix s hs
    rw [← Matrix.map_map]
    change ((centralOriginalOrdinaryGenericMatrix s hs).map
      (centralOrdinaryCompactDiagonalPullback s hs)).map (diagonalCompactOriginalPullback s hs) = _
    rw [centralOrdinaryCompactDiagonalPullback_matrix, Matrix.map_mul, Matrix.map_mul,
      diagonalCompactOriginalPullback_matrix]
    have hm (M : Matrix Idx Idx ℝ) : (M.map (algebraMap ℝ L)).map g = M.map (algebraMap ℝ O) :=
      Matrix.ext fun i j ↦ g.commutes (M i j)
    rw [hm, hm]
    let c := (C).val.map (algebraMap ℝ O)
    let e := ((C)⁻¹).val.map (algebraMap ℝ O)
    let M := centralOriginalOrdinaryGenericMatrix s hs
    change c * (e * M * c) * e = M
    calc
      c * (e * M * c) * e = (c * e) * M * (c * e) := by simp only [Matrix.mul_assoc]
      _ = M := by rw [show c * e = 1 from cartanFrame_mul_inverse s hs, Matrix.one_mul, Matrix.mul_one]
  have hf : f.comp g = AlgHom.id ℝ L := by
    apply diagonalCoordinate_ext s hs
    change (diagonalGenericMatrix s hs).map (f ∘ g) = diagonalGenericMatrix s hs
    rw [← Matrix.map_map]
    change ((diagonalGenericMatrix s hs).map (diagonalCompactOriginalPullback s hs)).map
      (centralOrdinaryCompactDiagonalPullback s hs) = _
    rw [diagonalCompactOriginalPullback_matrix, Matrix.map_mul, Matrix.map_mul,
      centralOrdinaryCompactDiagonalPullback_matrix]
    have hm (M : Matrix Idx Idx ℝ) : (M.map (algebraMap ℝ O)).map f = M.map (algebraMap ℝ L) :=
      Matrix.ext fun i j ↦ f.commutes (M i j)
    rw [hm, hm]
    let c := (C).val.map (algebraMap ℝ L)
    let e := ((C)⁻¹).val.map (algebraMap ℝ L)
    let M := diagonalGenericMatrix s hs
    change e * (c * M * e) * c = M
    calc
      e * (c * M * e) * c = (e * c) * M * (e * c) := by simp only [Matrix.mul_assoc]
      _ = M := by rw [show e * c = 1 from cartanFrame_inverse_mul s hs, Matrix.one_mul, Matrix.mul_one]
  exact AlgEquiv.ofAlgHom f g hf he

/-- Pullback is injective by the inverse change of frame. -/
theorem centralOrdinaryCompactDiagonalPullback_injective :
    Function.Injective (centralOrdinaryCompactDiagonalPullback s hs) :=
  (centralOrdinaryCompactDiagonalEquiv s hs).injective

/-- Complexification of the coordinate change on the full compact
inducing subgroup. -/
def centralOrdinaryCompactDiagonalComplexEquiv :
    (ℂ ⊗[ℝ] O) ≃ₐ[ℂ] (ℂ ⊗[ℝ] L) :=
  Algebra.TensorProduct.congr (AlgEquiv.refl : ℂ ≃ₐ[ℂ] ℂ)
    (centralOrdinaryCompactDiagonalEquiv s hs)

theorem centralOrdinaryCompactDiagonalComplexEquiv_matrix :
    (centralOriginalOrdinaryComplexGenericMatrix s hs).map
      (centralOrdinaryCompactDiagonalComplexEquiv s hs) =
        (C).val.map (algebraMap ℝ (ℂ ⊗[ℝ] L)) *
          lemma47SplitCompactComplexGenericMatrix d * ((C)⁻¹).val.map (algebraMap ℝ (ℂ ⊗[ℝ] L)) := by
  let f : L →ₐ[ℝ] ℂ ⊗[ℝ] L := Algebra.TensorProduct.includeRight
  let e := centralOrdinaryCompactDiagonalComplexEquiv s hs
  have hbase (t : O) : e ((1 : ℂ) ⊗ₜ[ℝ] t) = (1 : ℂ) ⊗ₜ[ℝ] (centralOrdinaryCompactDiagonalPullback s hs t) := rfl
  have h₀ : (centralOriginalOrdinaryComplexGenericMatrix s hs).map e =
      ((centralOriginalOrdinaryGenericMatrix s hs).map (centralOrdinaryCompactDiagonalPullback s hs)).map f := by
    ext i j
    exact hbase _
  rw [h₀, centralOrdinaryCompactDiagonalPullback_matrix, Matrix.map_mul, Matrix.map_mul]
  have h₁ (M : Matrix Idx Idx ℝ) : (M.map (algebraMap ℝ L)).map f =
      M.map (algebraMap ℝ (ℂ ⊗[ℝ] L)) := Matrix.ext fun i j ↦ f.commutes (M i j)
  rw [h₁, h₁]
  rfl

end ClassicalFPP.SectionFour
