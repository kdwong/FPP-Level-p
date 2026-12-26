import ClassicalFPP.SpinCovariance
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SpinOrthogonalSummands

noncomputable section

open CliffordAlgebra Langlands.RealCoveringGroups Langlands.ClassicalAndExceptionalGroups

namespace ClassicalFPP.SpinClifford

variable {I : Type} [Fintype I] [LinearOrder I]

private local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)

/-- The Euclidean hyperplane perpendicular to the distinguished coordinate. -/
def residualSpace (i₀ : I) : Submodule ℝ (I → ℝ) := LinearMap.ker (LinearMap.proj i₀)

def residualForm (i₀ : I) : QuadraticForm ℝ (residualSpace i₀) :=
  (realForm I).comp (residualSpace i₀).subtype

def residualEmbedding (i₀ : I) : residualForm i₀ →qᵢ realForm I where
  toLinearMap := (residualSpace i₀).subtype
  map_app' _ := rfl

def residualInclusion (i₀ : I) : spinGroup (residualForm i₀) →* compactSpin I :=
  spinMap (residualEmbedding i₀)

private theorem residual_orthogonal (i₀ : I) (v : residualSpace i₀) :
    (realForm I).IsOrtho v.val (Pi.basisFun ℝ I i₀) := by
  have hv : v.val i₀ = 0 := v.property
  apply QuadraticMap.isOrtho_def.mpr
  simp only [realForm, QuadraticMap.weightedSumSquares_apply, Pi.add_apply, smul_eq_mul]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = i₀
  · subst i
    simp [hv]
  · simp [Pi.basisFun_apply, hi]

theorem residual_fixes_coordinate (i₀ : I) (g : spinGroup (residualForm i₀)) :
    vectorRepresentation (residualInclusion i₀ g) (Pi.basisFun ℂ I i₀) = Pi.basisFun ℂ I i₀ := by
  have h := spinVectorAction_spinMap_eq_self_of_orthogonal (residualEmbedding i₀) g
    (Pi.basisFun ℝ I i₀) (residual_orthogonal i₀)
  change (Pi.basisFun ℂ I).constr ℂ
      (fun i j ↦ (((spinVectorAction (realForm I) (residualInclusion i₀ g) :
        Module.End ℝ (I → ℝ)) (Pi.basisFun ℝ I i)) j : ℂ)) (Pi.basisFun ℂ I i₀) = _
  rw [Module.Basis.constr_basis]
  funext i
  calc
    _ = ((Pi.basisFun ℝ I i₀) i : ℂ) := congrArg (fun v : I → ℝ ↦ (v i : ℂ)) h
    _ = _ := by by_cases hi : i = i₀ <;> simp [Pi.basisFun_apply, Pi.single_apply, hi]

variable {X : Type*} [AddCommGroup X] [Module ℂ X]
  (F : CliffordAlgebra (form I) ≃ₐ[ℂ] Module.End ℂ X)
  (he : Even (Fintype.card I)) (ε : ℂ) (i₀ : I)

/-- Multiplication by the fixed axis identifies the two half-spin restrictions to the residual spin group. -/
def residualHalfIntertwiner :
    Representation.IntertwiningMap ((halfRepresentation F ε).comp (residualInclusion i₀))
      ((halfRepresentation F (-ε)).comp (residualInclusion i₀)) := by
  refine ⟨halfMultiplication F.toAlgHom he ε i₀, fun g ↦ LinearMap.ext fun x ↦ ?_⟩
  have h := halfVector_covariant F he ε (residualInclusion i₀ g) (Pi.basisFun ℂ I i₀) x
  rw [residual_fixes_coordinate] at h
  exact h

def residualHalfEquiv :
    Representation.Equiv ((halfRepresentation F ε).comp (residualInclusion i₀))
      ((halfRepresentation F (-ε)).comp (residualInclusion i₀)) :=
  (residualHalfIntertwiner F he ε i₀).ofBijective (halfMultiplication_bijective F.toAlgHom he ε i₀)

@[simp] theorem residualHalfEquiv_apply_val (x : chirality F.toAlgHom ε) :
    (residualHalfEquiv F he ε i₀ x).val = coordinate F.toAlgHom i₀ x.val := rfl

end ClassicalFPP.SpinClifford
