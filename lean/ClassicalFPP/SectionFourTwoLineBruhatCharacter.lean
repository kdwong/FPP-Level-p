import ClassicalFPP.SectionThreeSl2Factorization
import ClassicalFPP.SectionFourTwoLineBruhatIntegral
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalLongRootSL2
import LanglandsLean.RepresentationTheory.RealCoveringGroups.Sl2DiagonalMultiplication
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexOneParameterCharacter

/-! The triangular inducing character on the real two-line root group. -/

noncomputable section

open Matrix Set Langlands.RealCoveringGroups ClassicalFPP.SectionThree

set_option autoImplicit false
set_option quotPrecheck false
namespace ClassicalFPP.SectionFour

local notation "B₂" => sl2UpperTriangular

/-- The positive split torus in the two-line upper triangular group. -/
def twoLineBorelDiagonal (t : ℝ) : B₂ :=
  ⟨sl2Diagonal t, sl2Diagonal_mem_upperTriangular t⟩

/-- The unipotent radical in the two-line upper triangular group. -/
def twoLineBorelUnipotent (u : ℝ) : B₂ :=
  ⟨sl2Unipotent u, sl2Unipotent_mem_upperTriangular u⟩

/-- The triangular factor in the opposite-unipotent integral belongs
to the upper triangular group of the two-line special linear group. -/
def twoLineBruhatSpecialLinearBorel (t : ℝ) (ht : t ∈ Ioo 0 Real.pi) : B₂ :=
  ⟨twoLineBruhatTriangular t ht, rfl⟩

/-- The diagonal entry in the Bruhat triangular factor is $\sin t$.
Its upper unipotent parameter is $\cot t$. -/
theorem twoLineBruhatSpecialLinearBorel_factorization (t : ℝ) (ht : t ∈ Ioo 0 Real.pi) :
    twoLineBruhatSpecialLinearBorel t ht =
      twoLineBorelDiagonal (Real.log (Real.sin t)) *
        twoLineBorelUnipotent (Real.cos t / Real.sin t) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  apply Subtype.ext
  apply Subtype.ext
  change (twoLineBruhatTriangular t ht).val =
    (sl2Diagonal (Real.log (Real.sin t)) * sl2Unipotent (Real.cos t / Real.sin t)).val
  rw [Matrix.SpecialLinearGroup.coe_mul, sl2Diagonal, Matrix.SpecialLinearGroup.diag2_coe',
    Real.exp_log hs, sl2Unipotent, Matrix.SpecialLinearGroup.transvection_coe]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twoLineBruhatTriangular, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single,
      mul_div_cancel₀, hs.ne']

/-- Every character of the two-line upper triangular group is
trivial on its upper unipotent subgroup. -/
theorem twoLineBorel_character_unipotent {D : Type*} [CommGroup D]
    (χ : B₂ →* D) (u : ℝ) : χ (twoLineBorelUnipotent u) = 1 := by
  let s := Real.log 2 / 2
  have hs : Real.exp (2 * s) = 2 := by
    rw [show 2 * s = Real.log 2 by dsimp [s]; ring, Real.exp_log (by norm_num)]
  have hconj : twoLineBorelDiagonal s * twoLineBorelUnipotent u =
      twoLineBorelUnipotent (u + u) * twoLineBorelDiagonal s := by
    apply Subtype.ext
    change sl2Diagonal s * sl2Unipotent u = sl2Unipotent (u + u) * sl2Diagonal s
    rw [sl2Diagonal_mul_unipotent, hs, two_mul]
  have h := congrArg χ hconj
  simp only [map_mul] at h
  rw [mul_comm (χ (twoLineBorelDiagonal s)), mul_left_inj] at h
  have hsum : twoLineBorelUnipotent (u + u) =
      twoLineBorelUnipotent u * twoLineBorelUnipotent u := by
    apply Subtype.ext
    exact Matrix.SpecialLinearGroup.transvection_add (by decide : (0 : Fin 2) ≠ 1) u u
  rw [hsum, map_mul] at h
  exact (mul_left_cancel ((mul_one _).trans h)).symm

/-- In the Bruhat integral the character of the upper triangular factor
is its value on the positive split diagonal alone. -/
theorem twoLineBruhat_character_eq_diagonal {D : Type*} [CommGroup D]
    (χ : B₂ →* D) (t : ℝ) (ht : t ∈ Ioo 0 Real.pi) :
    χ (twoLineBruhatSpecialLinearBorel t ht) =
      χ (twoLineBorelDiagonal (Real.log (Real.sin t))) := by
  rw [twoLineBruhatSpecialLinearBorel_factorization t ht, map_mul,
    twoLineBorel_character_unipotent, mul_one]

/-- A character of the two-line Borel with a specified differential
on the diagonal coroot has the corresponding power of the sine on
the Bruhat triangular factor. -/
theorem twoLineBruhat_character_eq_rpow (χ : B₂ →* ℂˣ) (a : ℝ)
    (hχ : HasDerivAt (fun s : ℝ ↦ (χ (twoLineBorelDiagonal s) : ℂ)) (a : ℂ) 0)
    (t : ℝ) (ht : t ∈ Ioo 0 Real.pi) :
    (χ (twoLineBruhatSpecialLinearBorel t ht) : ℂ) = (Real.sin t ^ a : ℝ) := by
  rw [twoLineBruhat_character_eq_diagonal χ t ht]
  let f (s : ℝ) := (χ (twoLineBorelDiagonal s) : ℂ)
  have hzero : f 0 = 1 := by
    have he : twoLineBorelDiagonal 0 = 1 := Subtype.ext sl2Diagonal_zero
    simp only [f, he, map_one, Units.val_one]
  have hmul (s t : ℝ) : f (s + t) = f s * f t := by
    have he : twoLineBorelDiagonal (s + t) = twoLineBorelDiagonal s * twoLineBorelDiagonal t :=
      Subtype.ext (sl2Diagonal_parameter_add s t)
    simp only [f, he, map_mul, Units.val_mul]
  have h := oneParameter_complex_eq_exp_of_hasDerivAt_zero f (a : ℂ) hzero hmul hχ
    (Real.log (Real.sin t))
  rw [Real.rpow_def_of_pos (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2),
    Complex.ofReal_exp, Complex.ofReal_mul]
  exact h

end ClassicalFPP.SectionFour

