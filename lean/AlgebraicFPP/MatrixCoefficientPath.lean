import AlgebraicFPP.EnvelopingInvariance
import AlgebraicFPP.RectangularCurve
import Mathlib.Data.Matrix.Basis

/-! The action of a single reflection on the rectangular summand of a real Lie algebra. -/

noncomputable section
open scoped Matrix Classical
set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 2600

namespace ClassicalFPP.EnvelopingPowers.FiniteDerivative

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {s : ℝ}

theorem sum {ι : Type*} (u : Finset ι) (p : ι → ℝ → V) (a : ι → V)
    (h : ∀ i ∈ u, FiniteDerivative s (p i) (a i)) :
    FiniteDerivative s (fun t ↦ ∑ i ∈ u, p i t) (∑ i ∈ u, a i) := by
  induction u using Finset.induction_on with
  | empty => simpa using const s (0 : V)
  | @insert i u hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

variable [Module ℝ V] [IsScalarTower ℝ ℂ V]
  {I J : Type} [Fintype I] [Fintype J]

/-- A differentiable matrix curve remains differentiable in the finite
span of its image under any real-linear map. -/
theorem matrix (L : Matrix I J ℝ →ₗ[ℝ] V) (M : ℝ → Matrix I J ℝ) (M' : Matrix I J ℝ)
    (h : ∀ i j, HasDerivAt (fun t ↦ M t i j) (M' i j) s) :
    FiniteDerivative s (fun t ↦ L (M t)) (L M') := by
  let b (i : I) (j : J) := L (Matrix.single i j 1)
  have expand (X : Matrix I J ℝ) :
      (∑ i, ∑ j, (X i j : ℂ) • b i j) = L X := by
    have he (i j) : (X i j : ℂ) • b i j = L (Matrix.single i j (X i j)) := by
      change algebraMap ℝ ℂ (X i j) • L (Matrix.single i j 1) = _
      rw [IsScalarTower.algebraMap_smul,← map_smul,Matrix.smul_single,smul_eq_mul,mul_one]
    simp_rw [he,← map_sum]
    exact congrArg L (Matrix.matrix_eq_sum_single X).symm
  have hd := sum Finset.univ (fun i t ↦ ∑ j, (M t i j : ℂ) • b i j)
    (fun i ↦ ∑ j, (M' i j : ℂ) • b i j) (fun i _ ↦
      sum Finset.univ (fun j t ↦ (M t i j : ℂ) • b i j)
        (fun j ↦ (M' i j : ℂ) • b i j) (fun j _ ↦ term (h i j).ofReal_comp (b i j)))
  simpa only [expand] using hd

end ClassicalFPP.EnvelopingPowers.FiniteDerivative

namespace ClassicalFPP.OrthogonalReflection
open EnvelopingPowers

variable {g I J : Type} [LieRing g] [LieAlgebra ℂ g] [Module ℝ g] [IsScalarTower ℝ ℂ g]
  [Fintype I] [Fintype J]

/-- The summand Z is fixed by the compact rotations. On the rectangular
summand the infinitesimal action is left multiplication by a real skew
matrix. -/
theorem bracket_path (T : Set g) (L : Matrix I J ℝ →ₗ[ℝ] g) (Z : g)
    (ha : ∀ Y : Matrix I I ℝ, Yᵀ = -Y → ∃ y ∈ T, ∀ X, ⁅y,Z + L X⁆ = L (Y * X))
    (h : Fintype.card J < Fintype.card I) (v : I → ℝ) (M : Matrix I J ℝ) :
    BracketPath T (Z + L M) (Z + L (reflectMatrix v M)) := by
  obtain ⟨p,h₀,h₁,hp⟩ := rotation_curve M h v
  refine ⟨fun t ↦ Z + L (p t),by simp only [h₀],by simp only [h₁],fun s ↦ ?_⟩
  obtain ⟨Y,hY,hd⟩ := hp s
  obtain ⟨y,hy,he⟩ := ha Y hY
  refine ⟨y,hy,?_⟩
  rw [he]
  simpa only [zero_add] using
    (FiniteDerivative.const s Z).add (FiniteDerivative.matrix L p (Y * p s) hd)

end ClassicalFPP.OrthogonalReflection
