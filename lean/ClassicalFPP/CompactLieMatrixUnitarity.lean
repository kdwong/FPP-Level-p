import ClassicalFPP.CompactMatrixLieGenerators
import ClassicalFPP.MatrixExponentialLieConjugation
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.Algebra.Star.Unitary

noncomputable section

open Matrix NormedSpace

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

variable {m n g : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Nonempty n]
  [LieRing g] [LieAlgebra ℂ g]

local notation "M" => Matrix n n ℂ
local notation "N" => Matrix m m ℂ
local notation "G" => Matrix.GeneralLinearGroup n ℂ

open scoped Matrix.Norms.L2Operator in
private theorem matrix_isCompact_unitary (m : Type*) [Fintype m] [DecidableEq m] :
    IsCompact (unitary (Matrix m m ℂ) : Set (Matrix m m ℂ)) := by
  cases subsingleton_or_nontrivial (Matrix m m ℂ)
  · exact (Set.toFinite _).isCompact
  · apply (isCompact_closedBall (0 : Matrix m m ℂ) 1).of_isClosed_subset isClosed_unitary
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_eq (CStarRing.norm_of_mem_unitary hu)

open scoped Matrix.Norms.Operator in
private theorem matrixExpUnit_mem_unitary (A : N) (h : star A = -A) :
    ((MatrixNormalization.matrixExpUnit A : Matrix.GeneralLinearGroup m ℂ) : N) ∈ unitary N := by
  let hstar : ContinuousStar N := ⟨by
    change Continuous (fun q : N ↦ fun i j ↦ star (q j i))
    exact continuous_pi fun i ↦ continuous_pi fun j ↦
      continuous_star.comp ((continuous_apply i).comp (continuous_apply j))⟩
  change exp A ∈ unitary N
  exact @NormedSpace.exp_mem_unitary_of_mem_skewAdjoint N _ _ _ _ hstar A (skewAdjoint.mem_iff.mpr h)

open scoped Matrix.Norms.Elementwise

private theorem matrixConjugation_mul (p q : G) (a : M) :
    matrixConjugation (p * q) a = matrixConjugation p (matrixConjugation q a) := by
  change (↑(p * q) : M) * a * (↑(p * q)⁻¹ : M) =
    (p : M) * ((q : M) * a * (↑q⁻¹ : M)) * (↑p⁻¹ : M)
  simp only [_root_.mul_inv_rev, Units.val_mul, mul_assoc]

/-- Suppose an irreducible matrix representation of a complex Lie algebra
has generators whose adjoint action is skew-Hermitian in fixed coordinates
on the Lie algebra and whose matrices have purely imaginary trace. The
representation admits a single positive Hermitian form invariant under
every one of the specified generators. -/
theorem exists_positive_form_of_compact_lie_action
    (r : g →ₗ⁅ℂ⁆ M) (hr : Function.Surjective (UniversalEnvelopingAlgebra.lift ℂ r))
    (e : g ≃ₗ[ℂ] (m → ℂ)) (X : Set g)
    (htr : ∀ x ∈ X, (r x).trace.re = 0)
    (hskew : ∀ x ∈ X,
      let A := LinearMap.toMatrix' ((e.toLinearMap.comp (LieAlgebra.ad ℂ g x)).comp e.symm.toLinearMap)
      Aᴴ = -A) :
    ∃ b : (n → ℂ) →ₗ⋆[ℂ] (n → ℂ) →ₗ[ℂ] ℂ,
      b.IsSymm ∧ (∀ x ∈ X, ∀ v w, b (r x *ᵥ v) w + b v (r x *ᵥ w) = 0) ∧
      ∀ v, v ≠ 0 → 0 < (b v v).re := by
  let R := r.toLinearMap.comp e.symm.toLinearMap
  let L : Subgroup G :=
    { carrier := {p | ‖(p : M).det‖ = 1 ∧ ∃ u : unitary N,
          ∀ v, matrixConjugation p (R v) = R ((u : N) *ᵥ v)}
      one_mem' := ⟨by simp, 1, by intro v; simp [matrixConjugation]⟩
      mul_mem' := by
        rintro p q ⟨hp, u, hu⟩ ⟨hq, u', hu'⟩
        refine ⟨by simp [Matrix.det_mul, hp, hq], u * u', fun v ↦ ?_⟩
        rw [matrixConjugation_mul, hu', hu, Matrix.mulVec_mulVec]
        rfl
      inv_mem' := by
        rintro p ⟨hp, u, hu⟩
        have hp' : ‖(↑p⁻¹ : M).det‖ = 1 := by
          have hh : ‖(p : M).det‖ * ‖(↑p⁻¹ : M).det‖ = 1 := by
            rw [← norm_mul, ← Matrix.det_mul, Units.mul_inv, Matrix.det_one, norm_one]
          simpa only [hp, one_mul] using hh
        refine ⟨hp', u⁻¹, fun v ↦ ?_⟩
        have h := hu ((↑u⁻¹ : N) *ᵥ v)
        rw [Matrix.mulVec_mulVec, show (u : N) * (↑u⁻¹ : N) = 1 from
          congrArg Subtype.val (mul_inv_cancel u), Matrix.one_mulVec] at h
        have hh := congrArg (matrixConjugation p⁻¹) h
        rw [← matrixConjugation_mul, inv_mul_cancel] at hh
        simpa [matrixConjugation] using hh.symm }
  have hbounded (x : g) : ∃ c : ℝ, ∀ p ∈ L, ‖matrixConjugation p (r x)‖ ≤ c := by
    have hcompact : IsCompact ((fun u : N ↦ R (u *ᵥ e x)) '' (unitary N : Set N)) :=
      (matrix_isCompact_unitary m).image
        ((R.comp ((Matrix.mulVecBilin ℂ ℂ).flip (e x))).continuous_of_finiteDimensional)
    obtain ⟨c, hc⟩ := (Metric.isBounded_iff_subset_closedBall (0 : M)).mp hcompact.isBounded
    refine ⟨c, fun p hp ↦ ?_⟩
    obtain ⟨_, u, hu⟩ := hp
    have he := hu (e x)
    change matrixConjugation p (r (e.symm (e x))) = _ at he
    rw [e.symm_apply_apply] at he
    simpa only [Metric.mem_closedBall, dist_zero_right] using hc ⟨u, u.property, he.symm⟩
  obtain ⟨b, hb, hinv, hpos⟩ := matrixSubgroup_exists_positive_form_of_bounded_lieGenerators
    r hr L (fun _ hp ↦ hp.1) hbounded
  refine ⟨b, hb, ?_, hpos⟩
  intro x hx
  apply MatrixNormalization.lieInvariant_of_matrixExp_invariant (r x) b
  intro t v w
  let A := LinearMap.toMatrix' ((e.toLinearMap.comp (LieAlgebra.ad ℂ g x)).comp e.symm.toLinearMap)
  let u : N := (MatrixNormalization.matrixExpUnit (t • A) : Matrix.GeneralLinearGroup m ℂ)
  have hu : u ∈ unitary N := by
    apply matrixExpUnit_mem_unitary
    rw [star_smul, star_trivial, Matrix.star_eq_conjTranspose, hskew x hx, smul_neg]
  let p := MatrixNormalization.matrixExpUnit (t • r x)
  have hp : p ∈ L := by
    have ht : (t • r x).trace.re = 0 := by
      rw [Matrix.trace_smul, Complex.smul_re, htr x hx, smul_zero]
    refine ⟨MatrixNormalization.norm_det_matrixExp_eq_one (t • r x) ht, ⟨u, hu⟩, ?_⟩
    intro y
    have hrA (z : m → ℂ) : R (A *ᵥ z) = r x * R z - R z * r x := by
      change r (e.symm (A *ᵥ z)) = _
      rw [show A *ᵥ z = e ⁅x, e.symm z⁆ from
        congrArg (fun f : (m → ℂ) →ₗ[ℂ] (m → ℂ) ↦ f z)
          (Matrix.toLin'_toMatrix' ((e.toLinearMap.comp (LieAlgebra.ad ℂ g x)).comp e.symm.toLinearMap)),
        e.symm_apply_apply, r.map_lie]
      rfl
    exact (MatrixNormalization.map_matrixExp_mulVec_eq_conj R (r x) A hrA y (t : ℂ)).symm
  exact hinv p hp v w

end ClassicalFPP
