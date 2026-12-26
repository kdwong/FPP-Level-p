import ClassicalFPP.SectionFourOrdinaryFlagBlockDeterminant
import ClassicalFPP.SectionFourTrivialParabolicComparison
import ClassicalFPP.ParabolicParameterCharacters

/-! Determinant characters on the actual real split flag parabolic. -/

noncomputable section

open Matrix Langlands.RealCoveringGroups
open scoped Matrix.Norms.Operator TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (c : Fin n → ℝ)

local notation "Ax" => Fin n ⊕ Fin n
local notation "P" => symplecticSplitFlagParabolic c
local notation "h₀" => (show 2 * 0 ≤ n from Nat.zero_le n)
local notation "C" => centralRealCartanChange (n := n) 0 h₀

private def splitFlagToMixedFrame : P →* centralRealSplitFlagParabolic h₀ c :=
  ((MulAut.conj (C)).toMonoidHom.comp (P).subtype).codRestrict _ (fun p ↦ by
    change (MulAut.conj ((C)⁻¹)) ((MulAut.conj (C)) p.val) ∈ P
    rw [show MulAut.conj ((C)⁻¹) = (MulAut.conj (C)).symm by
      rw [map_inv]; rfl, MulEquiv.symm_apply_apply]
    exact p.property)

private theorem from_mixed_frame (p : P) :
    ((C)⁻¹).val * (splitFlagToMixedFrame c p).val.val * (C).val = p.val.val := by
  have h : (MulAut.conj ((C)⁻¹)) ((MulAut.conj (C)) p.val) = p.val := by
    rw [show MulAut.conj ((C)⁻¹) = (MulAut.conj (C)).symm by
      rw [map_inv]; rfl, MulEquiv.symm_apply_apply]
  have he := congrArg Subtype.val h
  change ((C)⁻¹).val * (splitFlagToMixedFrame c p).val.val * (((C)⁻¹)⁻¹).val = p.val.val at he
  simpa only [inv_inv] using he

/-- The logarithm of the absolute determinant on the split eigenspace
of value `a`, for an element of the real flag parabolic. -/
def splitFlagGradeLogAbsDet (a : ℝ) : P →* Multiplicative ℝ :=
  (centralFlagGradeLogAbsDet h₀ c a).comp (splitFlagToMixedFrame c)

/-- The logarithmic determinant is computed on the corresponding diagonal
block of the original real defining matrix. -/
theorem splitFlagGradeLogAbsDet_apply (a : ℝ) (p : P) :
    (splitFlagGradeLogAbsDet c a p).toAdd =
      Real.log (p.val.val.submatrix
        (Subtype.val : OrdinaryFlagGrade c a → Ax) Subtype.val).det := by
  change (centralFlagGradeLogAbsDet h₀ c a (splitFlagToMixedFrame c p)).toAdd = _
  rw [centralFlagGradeLogAbsDet_apply, from_mixed_frame]

/-- On a finer parabolic, the logarithmic determinant on a coarser
graded quotient is the sum of the logarithmic determinants on its
finer graded quotients. -/
theorem splitFlagGradeLogAbsDet_refinement {x y : Fin n → ℝ}
    (hmono : ∀ i j, OrdinaryInduction.splitDiagonalWeights (R := ℝ) y i <
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) y j →
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) x i < OrdinaryInduction.splitDiagonalWeights (R := ℝ) x j)
    (p : symplecticSplitFlagParabolic x) (b : ℝ) :
    let q : symplecticSplitFlagParabolic y := ⟨p.val, fun i j h ↦
      p.property (neg_lt_neg (hmono i j (neg_lt_neg_iff.mp h)))⟩
    (splitFlagGradeLogAbsDet y b q).toAdd =
      ∑ a ∈ Finset.univ.image
        (fun i : OrdinaryFlagGrade y b ↦ -OrdinaryInduction.splitDiagonalWeights (R := ℝ) x i.val),
          (splitFlagGradeLogAbsDet x (-a) p).toAdd := by
  classical
  intro q
  let M := p.val.val.submatrix (Subtype.val : OrdinaryFlagGrade y b → Ax) (Subtype.val : OrdinaryFlagGrade y b → Ax)
  let f (i : OrdinaryFlagGrade y b) : ℝ := -OrdinaryInduction.splitDiagonalWeights (R := ℝ) x i.val
  have hM : M.BlockTriangular f := by
    intro i j h
    exact p.property h
  have heq (i j : Ax) (h : OrdinaryInduction.splitDiagonalWeights (R := ℝ) x i =
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) x j) :
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) y i = OrdinaryInduction.splitDiagonalWeights (R := ℝ) y j := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hl | hl
    · exact (ne_of_lt (hmono i j hl)) h
    · exact (ne_of_lt (hmono j i hl)) h.symm
  have hblock (a : ℝ) (ha : a ∈ Finset.univ.image f) :
      (M.toSquareBlock f a).det =
        (p.val.val.submatrix (Subtype.val : OrdinaryFlagGrade x (-a) → Ax) (Subtype.val : OrdinaryFlagGrade x (-a) → Ax)).det := by
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp ha
    have hu' : OrdinaryInduction.splitDiagonalWeights (R := ℝ) x u.val = -a := by
      exact neg_eq_iff_eq_neg.mp hu
    let e : {i : OrdinaryFlagGrade y b // f i = a} ≃ OrdinaryFlagGrade x (-a) :=
      { toFun := fun i ↦ ⟨i.val.val, neg_eq_iff_eq_neg.mp i.property⟩
        invFun := fun i ↦ ⟨⟨i.val, (heq i.val u.val (i.property.trans hu'.symm)).trans u.property⟩,
          neg_eq_iff_eq_neg.mpr i.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let N : Matrix (OrdinaryFlagGrade x (-a)) (OrdinaryFlagGrade x (-a)) ℝ :=
      p.val.val.submatrix Subtype.val Subtype.val
    exact Matrix.det_submatrix_equiv_self e N
  rw [splitFlagGradeLogAbsDet_apply]
  change Real.log M.det = ∑ a ∈ Finset.univ.image f, _
  rw [hM.det, Real.log_prod]
  · apply Finset.sum_congr rfl
    intro a ha
    rw [hblock a ha, splitFlagGradeLogAbsDet_apply]
  · intro a ha
    rw [hblock a ha]
    simpa only [centralFlagGradeGeneralLinear_matrix, from_mixed_frame] using
      (centralFlagGradeGeneralLinear h₀ x (-a) (splitFlagToMixedFrame x p)).det_ne_zero

/-- The logarithmic determinant of the real graded quotient differentiates
to the defining matrix trace on that quotient. -/
theorem splitFlagGradeLogAbsDet_hasDerivAt (a : ℝ)
    (γ : ℝ → P) (Y : Matrix Ax Ax ℝ) (hγ : γ 0 = 1)
    (hY : HasDerivAt (fun s ↦ (γ s).val.val) Y 0) :
    HasDerivAt (fun s ↦ (splitFlagGradeLogAbsDet c a (γ s)).toAdd)
      (∑ i : lemma47SplitFibre c a, Y i.val i.val) 0 := by
  have h := centralFlagGradeLogAbsDet_hasDerivAt_curve h₀ c a
    (splitFlagToMixedFrame c ∘ γ) Y (by simp [hγ])
  apply h
  simpa only [Function.comp_apply, from_mixed_frame] using hY

/-- The logarithmic determinant of a split graded quotient depends
continuously on the original defining matrix of the flag stabilizer. -/
theorem splitFlagGradeLogAbsDet_continuous {D : Type} [TopologicalSpace D]
    (a : ℝ) (g : D → P) (hg : Continuous (fun p ↦ (g p).val.val)) :
    Continuous (fun p ↦ (splitFlagGradeLogAbsDet c a (g p)).toAdd) := by
  apply centralFlagGradeLogAbsDet_continuous h₀ c a (splitFlagToMixedFrame c ∘ g)
  exact hg.congr fun p ↦ (from_mixed_frame c (g p)).symm

/-- The logarithmic determinant on each graded quotient vanishes on
the orthogonal points of the split flag parabolic. -/
theorem splitFlagGradeLogAbsDet_eq_zero_of_orthogonal (a : ℝ)
    (g : P) (hg : g.val.val.transpose * g.val.val = 1) :
    (splitFlagGradeLogAbsDet c a g).toAdd = 0 := by
  let K := symplecticOrthogonalSubgroup (Fin n)
  let p : K := ⟨g.val, (Matrix.mem_orthogonalGroup_iff' _ _).mpr hg⟩
  let k : K := ⟨C, (Matrix.mem_orthogonalGroup_iff' _ _).mpr
    (centralRealCartanChange_orthogonal 0 h₀)⟩
  exact centralFlagGradeLogAbsDet_eq_zero_of_orthogonal h₀ c a (splitFlagToMixedFrame c g)
    ((Matrix.mem_orthogonalGroup_iff' _ _).mp (k * p * k⁻¹).property)

section Parameters

variable {J : Type} [Fintype J] (a : J → ℝ) (t : J → ℂ)

/-- The family of logarithmic determinants of the prescribed graded
quotients. -/
def splitFlagLogAbsDeterminants : P →* Multiplicative (J → ℝ) where
  toFun g := Multiplicative.ofAdd (fun j ↦ (splitFlagGradeLogAbsDet c (a j) g).toAdd)
  map_one' := by
    apply Multiplicative.toAdd.injective
    funext j
    change (splitFlagGradeLogAbsDet c (a j) 1).toAdd = 0
    rw [map_one]
    rfl
  map_mul' g h := by
    apply Multiplicative.toAdd.injective
    funext j
    change (splitFlagGradeLogAbsDet c (a j) (g * h)).toAdd =
      (splitFlagGradeLogAbsDet c (a j) g).toAdd + (splitFlagGradeLogAbsDet c (a j) h).toAdd
    rw [map_mul]
    rfl

/-- The complex linear combination of the real logarithmic determinants
with the given complex exponents. -/
def splitFlagParameterEvaluation : (J → ℝ) →ₗ[ℝ] ℂ :=
  ∑ j, t j • (Complex.ofRealCLM.toLinearMap.comp (LinearMap.proj j))

/-- The actual determinant character with the prescribed exponents. -/
def splitFlagParameterCharacter : P →* ℂˣ :=
  NormalizedParabolic.parameterCharacter (splitFlagLogAbsDeterminants c a) (splitFlagParameterEvaluation t)

theorem splitFlagParameterCharacter_apply (g : P) :
    (splitFlagParameterCharacter c a t g : ℂ) =
      Complex.exp (∑ j, t j * (splitFlagGradeLogAbsDet c (a j) g).toAdd) := by
  rw [splitFlagParameterCharacter, NormalizedParabolic.parameterCharacter_apply]
  simp only [splitFlagParameterEvaluation, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, smul_eq_mul]
  rfl

/-- The determinant parameter is trivial on the actual compact
intersection of the flag parabolic. -/
theorem splitFlagParameterCharacter_eq_one_of_orthogonal (g : P)
    (hg : g.val.val.transpose * g.val.val = 1) : splitFlagParameterCharacter c a t g = 1 := by
  apply Units.ext
  rw [splitFlagParameterCharacter_apply]
  simp only [splitFlagGradeLogAbsDet_eq_zero_of_orthogonal c _ g hg, Complex.ofReal_zero,
    mul_zero, Finset.sum_const_zero, Complex.exp_zero, Units.val_one]

/-- The actual determinant character and the algebraic parameter have
the same differential along differentiable curves through the identity
in the original real flag parabolic. -/
theorem splitFlagParameterCharacter_hasDerivAt
    (γ : ℝ → P) (hγ : γ 0 = 1) (Y : lemma47SplitParabolicMatrixLie (S := ℝ) c)
    (hY : HasDerivAt (fun s ↦ (γ s).val.val) Y.val.val 0) :
    HasDerivAt (fun s ↦ (splitFlagParameterCharacter c a t (γ s) : ℂ))
      ((lemma47SplitDeterminantParameters c a t).differential (lemma47SplitRealParabolicTangent c Y)) 0 := by
  have h (j : J) : HasDerivAt (fun s ↦ t j * ((splitFlagGradeLogAbsDet c (a j) (γ s)).toAdd : ℂ))
      (t j * (∑ i : lemma47SplitFibre c (a j), Y.val.val i.val i.val : ℝ)) 0 :=
    (splitFlagGradeLogAbsDet_hasDerivAt c (a j) γ Y.val.val hγ hY).ofReal_comp.const_mul (t j)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦ h j)
  have hz : (∑ j, t j * ((splitFlagGradeLogAbsDet c (a j) (γ 0)).toAdd : ℂ)) = 0 := by
    simp only [hγ, map_one]
    change (∑ j, t j * ((0 : ℝ) : ℂ)) = 0
    simp
  have hd := hsum.cexp
  rw [hz, Complex.exp_zero, one_mul] at hd
  have he : (lemma47SplitDeterminantParameters c a t).differential (lemma47SplitRealParabolicTangent c Y) =
      ∑ j, t j * (∑ i : lemma47SplitFibre c (a j), Y.val.val i.val i.val : ℝ) := by
    rw [lemma47SplitRealParabolicTangent_parameter]
    apply Finset.sum_congr rfl
    intro j _
    rw [Complex.ofReal_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change ((if OrdinaryInduction.splitDiagonalWeights (R := ℝ) c i.val =
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) c i.val then Y.val.val i.val i.val else 0 : ℝ) : ℂ)
        = (Y.val.val i.val i.val : ℂ)
    rw [if_pos rfl]
  simpa only [splitFlagParameterCharacter_apply, he] using hd

end Parameters

end ClassicalFPP.SectionFour
