import ClassicalFPP.SectionFiveExchangeOriginalEmbedding
import ClassicalFPP.SectionFiveExchangeUpperParabolic
import ClassicalFPP.SectionFiveQuaternionicOrdinaryProjection
import ClassicalFPP.SectionFiveQuaternionicOrdinaryRegularCoordinates

/-! The exchange factor and its upper parabolic in the original ambient algebra.

The ordinary parabolic is the previously defined sum of nonnegative
adjoint eigenspaces. Its compatibility with the upper exchange parabolic
is proved with the specified ordering of the original two lines.
The parameters `d` are the coefficients of the real split grading element.
Draft awaiting its first examination.
-/

noncomputable section
open LieAlgebra LieModule Matrix Langlands.RealCoveringGroups
open scoped TensorProduct BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing

local notation "ε" => ClassicalFPP.SectionSix.signaturePlaneSign (Fin (2 + 0)) (Fin 2)
local notation "g" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "Mat" => exchangeMatrix (Fin 2)

/-- The whole exchange algebra lies in the actual zero-grade Levi of
the common original split element. -/
theorem exchangeOriginalLieHom_mem_common_levi (e : Fin 2 ≃ Fin 2) (Y : Mat) :
    exchangeOriginalLieHom e Y ∈ quaternionicResidualOrdinaryLevi 2 0 (fun _ ↦ 1) := by
  change ⁅(1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement 2 0 (fun _ ↦ 1),
    exchangeOriginalLieHom e Y⁆ = 0
  exact exchangeOriginalLieHom_common_split_lie_eq_zero e Y

/-- Codomain restriction of the existing exchange homomorphism to the
original common Levi; the underlying ambient map is unchanged. -/
def exchangeOriginalCommonLeviHom (e : Fin 2 ≃ Fin 2) :
    Mat →ₗ⁅ℂ⁆ quaternionicResidualOrdinaryLevi 2 0 (fun _ ↦ 1) where
  toLinearMap := (exchangeOriginalLieHom e).toLinearMap.codRestrict _
    (exchangeOriginalLieHom_mem_common_levi e)
  map_lie' {X Y} := Subtype.ext ((exchangeOriginalLieHom e).map_lie X Y)

private theorem exchangeMatrixDiagonal_lie_single (w : ExchangeIndex → ℂ)
    (i j : ExchangeIndex) (c : ℂ) :
    ⁅Matrix.diagonal w, Matrix.single i j c⁆ = (w i - w j) • Matrix.single i j c := by
  ext a b
  simp only [Ring.lie_def, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.smul_apply, smul_eq_mul]
  rw [Matrix.single_apply]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    ring
  · simp

/-- The weight of every original exchange matrix unit is the difference
of its two specified original line parameters. -/
theorem exchangeOriginalLieHom_single_weight
    (e : Fin 2 ≃ Fin 2) (d : Fin 2 → ℝ) (i j : ExchangeIndex) (c : ℂ) :
    ⁅(1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement 2 0 d,
      exchangeOriginalLieHom e (Matrix.single i j c)⁆ =
      ((d (e (exchangePlane i)) - d (e (exchangePlane j)) : ℝ) : ℂ) •
        exchangeOriginalLieHom e (Matrix.single i j c) := by
  let w : ExchangeIndex → ℂ :=
    Sum.elim (fun a ↦ (d (e a) : ℂ)) (fun a ↦ (d (e a) : ℂ))
  let r : ℝ := d (e (exchangePlane i)) - d (e (exchangePlane j))
  have hw (a : ExchangeIndex) : w a = (d (e (exchangePlane a)) : ℂ) := by
    cases a <;> rfl
  calc
    _ = exchangeOriginalLieHom e ⁅Matrix.diagonal w, Matrix.single i j c⁆ :=
      exchangeOriginalLieHom_bracket_split e d _
    _ = exchangeOriginalLieHom e ((w i - w j) • Matrix.single i j c) :=
      congrArg (exchangeOriginalLieHom e) (exchangeMatrixDiagonal_lie_single w i j c)
    _ = (w i - w j) • exchangeOriginalLieHom e (Matrix.single i j c) :=
      (exchangeOriginalLieHom e).map_smul _ _
    _ = _ := by simp only [hw, r, Complex.ofReal_sub]

private theorem exchangeSupportedMatrix_image_mem
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f : Mat →ₗ[ℂ] V) (S : Submodule ℂ V) (rel : ExchangeIndex → ExchangeIndex → Prop)
    (hsingle : ∀ i j, rel i j → ∀ c : ℂ, f (Matrix.single i j c) ∈ S)
    (Y : Mat) (hY : ∀ i j, ¬rel i j → Y i j = 0) : f Y ∈ S := by
  classical
  have hsum : f Y = ∑ i : ExchangeIndex, ∑ j : ExchangeIndex, f (Matrix.single i j (Y i j)) :=
    (congrArg f (Matrix.matrix_eq_sum_single Y)).trans (by simp only [map_sum])
  rw [hsum]
  apply S.sum_mem
  intro i _
  apply S.sum_mem
  intro j _
  by_cases hij : rel i j
  · exact hsingle i j hij _
  · simpa only [hY i j hij, Matrix.single_zero, map_zero] using S.zero_mem

/-- Every permitted exchange matrix unit belongs to a nonnegative
adjoint eigenspace of the original real split element. -/
theorem exchangeOriginalLieHom_single_mem_parabolic
    (e : Fin 2 ≃ Fin 2) (d : Fin 2 → ℝ)
    (horder : Antitone (fun i ↦ d (e i)))
    (i j : ExchangeIndex) (hij : exchangePlane i ≤ exchangePlane j) (c : ℂ) :
    exchangeOriginalLieHom e (Matrix.single i j c) ∈ quaternionicResidualOrdinaryParabolic 2 0 d := by
  let r : ℝ := d (e (exchangePlane i)) - d (e (exchangePlane j))
  have hr : 0 ≤ r := sub_nonneg.mpr (horder hij)
  change exchangeOriginalLieHom e (Matrix.single i j c) ∈
    (quaternionicResidualOrdinaryParabolic 2 0 d).toSubmodule
  apply Submodule.mem_iSup_of_mem ⟨r, hr⟩
  exact Module.End.mem_eigenspace_iff.mpr (exchangeOriginalLieHom_single_weight e d i j c)

/-- The specified upper exchange parabolic is contained in the actual
original ordinary parabolic whenever the two grading parameters have
the stated order. Equal parameters are included. -/
theorem exchangeOriginalLieHom_upper_mem_parabolic
    (e : Fin 2 ≃ Fin 2) (d : Fin 2 → ℝ)
    (horder : Antitone (fun i ↦ d (e i))) (Y : exchangeUpperParabolic) :
    exchangeOriginalLieHom e Y.val ∈ quaternionicResidualOrdinaryParabolic 2 0 d := by
  exact exchangeSupportedMatrix_image_mem (exchangeOriginalLieHom e).toLinearMap
    (quaternionicResidualOrdinaryParabolic 2 0 d).toSubmodule
    (fun i j ↦ exchangePlane i ≤ exchangePlane j)
    (fun i j hij c ↦ exchangeOriginalLieHom_single_mem_parabolic e d horder i j hij c)
    Y.val Y.property

/-- A strictly upper exchange matrix unit has a positive original
adjoint weight whenever the two grading parameters are strictly ordered. -/
theorem exchangeOriginalLieHom_single_mem_radical
    (e : Fin 2 ≃ Fin 2) (d : Fin 2 → ℝ)
    (horder : StrictAnti (fun i ↦ d (e i)))
    (i j : ExchangeIndex) (hij : exchangePlane i < exchangePlane j) (c : ℂ) :
    exchangeOriginalLieHom e (Matrix.single i j c) ∈ quaternionicResidualOrdinaryRadical 2 0 d := by
  let r : ℝ := d (e (exchangePlane i)) - d (e (exchangePlane j))
  have hr : 0 < r := sub_pos.mpr (horder hij)
  change exchangeOriginalLieHom e (Matrix.single i j c) ∈
    (quaternionicResidualOrdinaryRadical 2 0 d).toSubmodule
  rw [quaternionicResidualOrdinaryRadical_eigenspaces]
  exact Submodule.mem_iSup_of_mem r (Submodule.mem_iSup_of_mem hr
    (Module.End.mem_eigenspace_iff.mpr (exchangeOriginalLieHom_single_weight e d i j c)))

/-- The actual strict upper exchange radical maps into the original
ordinary radical; the image is not merely assumed to be nilpotent. -/
theorem exchangeOriginalLieHom_nil_mem_radical
    (e : Fin 2 ≃ Fin 2) (d : Fin 2 → ℝ)
    (horder : StrictAnti (fun i ↦ d (e i))) (Y : exchangeUpperNilradical) :
    exchangeOriginalLieHom e Y.val ∈ quaternionicResidualOrdinaryRadical 2 0 d := by
  exact exchangeSupportedMatrix_image_mem (exchangeOriginalLieHom e).toLinearMap
    (quaternionicResidualOrdinaryRadical 2 0 d).toSubmodule
    (fun i j ↦ exchangePlane i < exchangePlane j)
    (fun i j hij c ↦ exchangeOriginalLieHom_single_mem_radical e d horder i j hij c)
    Y.val Y.property

/-- The original parabolic homomorphism is the codomain restriction of
the same ambient exchange homomorphism. -/
def exchangeOriginalUpperParabolicHom (e : Fin 2 ≃ Fin 2) (d : Fin 2 → ℝ)
    (horder : Antitone (fun i ↦ d (e i))) :
    exchangeUpperParabolic →ₗ⁅ℂ⁆ quaternionicResidualOrdinaryParabolic 2 0 d where
  toLinearMap := ((exchangeOriginalLieHom e).toLinearMap.comp
    exchangeUpperParabolic.incl.toLinearMap).codRestrict _
      (exchangeOriginalLieHom_upper_mem_parabolic e d horder)
  map_lie' {X Y} := Subtype.ext ((exchangeOriginalLieHom e).map_lie X.val Y.val)

/-- The previously established original Levi projection annihilates the
embedded exchange radical. -/
theorem exchangeOriginalUpperParabolicHom_nil_projection
    (e : Fin 2 ≃ Fin 2) (d : Fin 2 → ℝ)
    (horder : StrictAnti (fun i ↦ d (e i))) (Y : exchangeUpperNilradical) :
    quaternionicResidualOrdinaryLeviProjection 2 0 d
      (exchangeOriginalUpperParabolicHom e d horder.antitone
        (LieSubalgebra.inclusion exchangeUpperNilradical_le Y)) = 0 := by
  apply (quaternionicResidualOrdinaryLeviProjection_kernel 2 0 d _).2
  exact exchangeOriginalLieHom_nil_mem_radical e d horder Y

/-- The strictly upper exchange radical has split adjoint weight two. -/
theorem exchangeUpperNilradical_split_lie (Y : exchangeUpperNilradical) :
    ⁅exchangeDiagonal, Y.val⁆ = (2 : ℂ) • Y.val := by
  ext i j
  simp only [Ring.lie_def, exchangeDiagonal, Matrix.sub_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  change (if exchangePlane i = 0 then (1 : ℂ) else -1) * Y.val i j -
    Y.val i j * (if exchangePlane j = 0 then (1 : ℂ) else -1) = 2 * Y.val i j
  by_cases hij : exchangePlane i < exchangePlane j
  · have hi : exchangePlane i = 0 := by omega
    have hj : exchangePlane j = 1 := by omega
    rw [hi, hj]
    norm_num <;> ring
  · simp only [Y.property i j hij, mul_zero, zero_mul, sub_zero]

/-- Every original parabolic Lie character vanishes on the embedded
exchange radical, because its local split adjoint weight is nonzero. -/
theorem exchangeOriginalUpperParabolicHom_nil_character
    (e : Fin 2 ≃ Fin 2) (d : Fin 2 → ℝ)
    (horder : Antitone (fun i ↦ d (e i)))
    (χ : quaternionicResidualOrdinaryParabolic 2 0 d →ₗ⁅ℂ⁆ ℂ)
    (Y : exchangeUpperNilradical) :
    χ (exchangeOriginalUpperParabolicHom e d horder
      (LieSubalgebra.inclusion exchangeUpperNilradical_le Y)) = 0 := by
  let ψ := χ.comp (exchangeOriginalUpperParabolicHom e d horder)
  let y := LieSubalgebra.inclusion exchangeUpperNilradical_le Y
  have hbr : ⁅exchangeUpperSplit, y⁆ = (2 : ℂ) • y :=
    Subtype.ext (exchangeUpperNilradical_split_lie Y)
  have hzero : ⁅ψ exchangeUpperSplit, ψ y⁆ = 0 := by
    change ψ exchangeUpperSplit * ψ y - ψ y * ψ exchangeUpperSplit = 0
    exact sub_eq_zero.mpr (mul_comm _ _)
  have he : (2 : ℂ) • ψ y = 0 := calc
    _ = ψ ((2 : ℂ) • y) := (ψ.map_smul _ _).symm
    _ = ψ ⁅exchangeUpperSplit, y⁆ := congrArg ψ hbr.symm
    _ = ⁅ψ exchangeUpperSplit, ψ y⁆ := ψ.map_lie _ _
    _ = 0 := hzero
  exact (smul_eq_zero.mp he).resolve_left (by norm_num)

/-- Every inducing action obtained from the actual original Levi
projection and a parabolic character is zero on the exchange radical. -/
theorem exchangeOriginalUpperParabolicHom_nil_coefficient
    (e : Fin 2 ≃ Fin 2) (d : Fin 2 → ℝ)
    (horder : StrictAnti (fun i ↦ d (e i)))
    {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
    (σ : quaternionicResidualOrdinaryLevi 2 0 d →ₗ⁅ℂ⁆ Module.End ℂ Z)
    (χ : quaternionicResidualOrdinaryParabolic 2 0 d →ₗ⁅ℂ⁆ ℂ)
    (Y : exchangeUpperNilradical) (z : Z) :
    σ (quaternionicResidualOrdinaryLeviProjection 2 0 d
        (exchangeOriginalUpperParabolicHom e d horder.antitone
          (LieSubalgebra.inclusion exchangeUpperNilradical_le Y))) z +
      χ (exchangeOriginalUpperParabolicHom e d horder.antitone
        (LieSubalgebra.inclusion exchangeUpperNilradical_le Y)) • z = 0 := by
  have hp := exchangeOriginalUpperParabolicHom_nil_projection e d horder Y
  have hc := exchangeOriginalUpperParabolicHom_nil_character e d horder.antitone χ Y
  calc
    _ = σ 0 z + (0 : ℂ) • z :=
      congrArg₂ (fun A b ↦ σ A z + b • z) hp hc
    _ = 0 := by simp only [map_zero, LinearMap.zero_apply, zero_smul, add_zero]

/-- Reversal makes the existing increasing regular grading strictly antitone. -/
theorem exchangeOriginalRegularOrder_strictAnti :
    StrictAnti (fun i ↦ quaternionicResidualRegularParameters 2 (Equiv.swap (0 : Fin 2) 1 i)) := by
  intro i j hij
  have hi : i = 0 := by omega
  have hj : j = 1 := by omega
  subst i
  subst j
  norm_num [quaternionicResidualRegularParameters, Equiv.swap_apply_def]

/-- The existing original regular grading is increasing in the line index.
Its upper exchange parabolic therefore uses the reversed order of the two lines. -/
theorem exchangeOriginalLieHom_upper_mem_regular_parabolic (Y : exchangeUpperParabolic) :
    exchangeOriginalLieHom (Equiv.swap (0 : Fin 2) 1) Y.val ∈
      quaternionicResidualOrdinaryParabolic 2 0 (quaternionicResidualRegularParameters 2) :=
  exchangeOriginalLieHom_upper_mem_parabolic (Equiv.swap (0 : Fin 2) 1)
    (quaternionicResidualRegularParameters 2) exchangeOriginalRegularOrder_strictAnti.antitone Y

/-- The prescribed exchange parabolic in the original regular ordinary datum. -/
def exchangeOriginalRegularParabolicHom :
    exchangeUpperParabolic →ₗ⁅ℂ⁆
      quaternionicResidualOrdinaryParabolic 2 0 (quaternionicResidualRegularParameters 2) :=
  exchangeOriginalUpperParabolicHom (Equiv.swap (0 : Fin 2) 1)
    (quaternionicResidualRegularParameters 2) exchangeOriginalRegularOrder_strictAnti.antitone

end ClassicalFPP.SectionFive
