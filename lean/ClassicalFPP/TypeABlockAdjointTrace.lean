import ClassicalFPP.BlockTriangularTrace
import ClassicalFPP.TypeABlockDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.MatrixGroupLieDifferential

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open Matrix Langlands.RealCoveringGroups ClassicalFPP.NormalizedParabolic
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace ClassicalFPP.MatrixNormalization

attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance] parabolicChart parabolicLie parabolicComplete parabolicLocallyCompact
attribute [local instance] secondCountableTopology_typeAGeneralLinear

private local instance blockAdjointTraceRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {J A D : Type*} [Fintype J] [LinearOrder J]
  [Fintype A] [LinearOrder A] [Fintype D] [LinearOrder D]

local notation "m[" e "]" => typeATwoBlockWeights (e)
local notation "P[" e "]" => cocharacterMatrixStabilizer (B := ℝ) m[e]
local notation "T[" e "]" => ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i : J ↦ -m[e] i))
local notation "I[" e "]" => 𝓘(ℝ, T[e])
local notation "L[" e "]" => GroupLieAlgebra I[e] P[e]
local notation "idxA[" e "]" => (fun a : A ↦ (e).symm (Sum.inl a))
local notation "idxD[" e "]" => (fun d : D ↦ (e).symm (Sum.inr d))

local instance blockParabolicSecondCountable (e : J ≃ A ⊕ D) :
    SecondCountableTopology P[e] := by
  letI : SecondCountableTopology (GL J ℝ) :=
    Units.isOpenEmbedding_val.toIsEmbedding.secondCountableTopology
  exact TopologicalSpace.Subtype.secondCountableTopology (P[e] : Set (GL J ℝ))

theorem trace_generalLinear_lie_ad
    (X : GroupLieAlgebra 𝓘(ℝ, Matrix J J ℝ) (GL J ℝ)) :
    LinearMap.trace ℝ (GroupLieAlgebra 𝓘(ℝ, Matrix J J ℝ) (GL J ℝ))
      (LieAlgebra.ad ℝ (GroupLieAlgebra 𝓘(ℝ, Matrix J J ℝ) (GL J ℝ)) X) = 0 := by
  let E := LieGroups.unitsLieAlgebraEquiv (A := Matrix J J ℝ)
  rw [← LinearMap.trace_conj' (LieAlgebra.ad ℝ _ X) E.toLinearEquiv,
    LieAlgebra.conj_ad_apply, trace_matrix_ad]

omit [LinearOrder A] [LinearOrder D] in
theorem trace_typeABlock_ad (e : J ≃ A ⊕ D) (X : T[e]) :
    LinearMap.trace ℝ T[e] (LieAlgebra.ad ℝ T[e] X) =
      (Fintype.card D : ℝ) * Matrix.trace (X.val.submatrix idxA[e] idxA[e]) -
        (Fintype.card A : ℝ) * Matrix.trace (X.val.submatrix idxD[e] idxD[e]) := by
  rw [trace_blockTriangular_ad]
  rw [← (e.prodCongr e).symm.sum_comp
    (fun ij : J × J ↦ if -m[e] ij.2 < -m[e] ij.1 then 0 else X.val ij.1 ij.1 - X.val ij.2 ij.2)]
  simp [Fintype.sum_prod_type, Fintype.sum_sum_type, typeATwoBlockWeights,
    Matrix.trace, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, nsmul_eq_mul]

private theorem leviBlocks_val (e : J ≃ A ⊕ D) (g : P[e]) :
    ((leviBlocks e g).1.val, (leviBlocks e g).2.val) =
      (g.val.val.submatrix idxA[e] idxA[e], g.val.val.submatrix idxD[e] idxD[e]) := by
  have h := typeATwoBlockLeviMulEquiv_submatrix e (leviBlocks e g)
  have hr : typeATwoBlockLeviMulEquiv e (leviBlocks e g) =
      typeAParabolicLeviRetraction m[e] g := MulEquiv.apply_symm_apply _ _
  rw [hr] at h
  apply Prod.ext
  · ext a b
    have hab := congrArg (fun M : Matrix (A ⊕ D) (A ⊕ D) ℝ ↦ M (.inl a) (.inl b)) h
    change (typeAParabolicLeviRetraction m[e] g).val.val (idxA[e] a) (idxA[e] b) =
      (leviBlocks e g).1.val a b at hab
    rw [typeAParabolicLeviRetraction_apply] at hab
    simpa [typeATwoBlockWeights] using hab.symm
  · ext a b
    have hab := congrArg (fun M : Matrix (A ⊕ D) (A ⊕ D) ℝ ↦ M (.inr a) (.inr b)) h
    change (typeAParabolicLeviRetraction m[e] g).val.val (idxD[e] a) (idxD[e] b) =
      (leviBlocks e g).2.val a b at hab
    rw [typeAParabolicLeviRetraction_apply] at hab
    simpa [typeATwoBlockWeights] using hab.symm

private theorem matrixDifferential_linear_relation
    {E H G B : Type*} [Fintype B] [DecidableEq B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [Group G] [TopologicalSpace G] [ChartedSpace H G]
    [LieGroup I ∞ G]
    (ρ : G →* GL J ℝ) (hρ : ContMDiff I 𝓘(ℝ, Matrix J J ℝ) ∞ ρ)
    (σ : G →* GL B ℝ) (hσ : ContMDiff I 𝓘(ℝ, Matrix B B ℝ) ∞ σ)
    (T : Matrix J J ℝ →L[ℝ] Matrix B B ℝ)
    (h : ∀ g, (σ g).val = T (ρ g).val) (X : GroupLieAlgebra I G) :
    matrixGroupLieDifferential σ hσ X = T (matrixGroupLieDifferential ρ hρ X) := by
  rw [matrixGroupLieDifferential_apply, matrixGroupLieDifferential_apply]
  have he : (fun g ↦ (σ g).val) = T ∘ (fun g ↦ (ρ g).val) := funext h
  rw [he]
  have hc := mfderiv_comp_apply (I := I) (I' := 𝓘(ℝ, Matrix J J ℝ))
    (I'' := 𝓘(ℝ, Matrix B B ℝ)) (f := fun g : G ↦ (ρ g).val) (g := T)
    (1 : G) T.mdifferentiableAt
    ((Units.contMDiff_val.comp hρ).mdifferentiableAt (by simp) (x := (1 : G))) X
  rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at hc
  change @Eq (Matrix B B ℝ)
    (mfderiv I 𝓘(ℝ, Matrix B B ℝ) (T ∘ (fun g : G ↦ (ρ g).val)) 1 X)
    (T (mfderiv I 𝓘(ℝ, Matrix J J ℝ) (fun g : G ↦ (ρ g).val) 1 X)) at hc
  exact hc

theorem blockTraceDifferential_eq_matrix (e : J ≃ A ⊕ D) (X : L[e]) :
    let Y := matrixGroupLieDifferential (P[e]).subtype
      (contMDiff_typeAParabolic_typeAParabolicLevi_subtype m[e]).1 X
    blockTraceDifferential e X =
      (Matrix.trace (Y.submatrix idxA[e] idxA[e]), Matrix.trace (Y.submatrix idxD[e] idxD[e])) := by
  intro Y
  let TA : Matrix J J ℝ →L[ℝ] Matrix A A ℝ :=
    ({ toFun := fun M ↦ M.submatrix idxA[e] idxA[e],
       map_add' := fun _ _ ↦ rfl,
       map_smul' := fun _ _ ↦ rfl } : Matrix J J ℝ →ₗ[ℝ] Matrix A A ℝ).toContinuousLinearMap
  let TD : Matrix J J ℝ →L[ℝ] Matrix D D ℝ :=
    ({ toFun := fun M ↦ M.submatrix idxD[e] idxD[e],
       map_add' := fun _ _ ↦ rfl,
       map_smul' := fun _ _ ↦ rfl } : Matrix J J ℝ →ₗ[ℝ] Matrix D D ℝ).toContinuousLinearMap
  have hA := matrixDifferential_linear_relation (P[e]).subtype
    (contMDiff_typeAParabolic_typeAParabolicLevi_subtype m[e]).1
    ((MonoidHom.fst (GL A ℝ) (GL D ℝ)).comp (leviBlocks e)) (contMDiff_leviBlocks e).fst
    TA (fun g ↦ congrArg Prod.fst (leviBlocks_val e g)) X
  have hD := matrixDifferential_linear_relation (P[e]).subtype
    (contMDiff_typeAParabolic_typeAParabolicLevi_subtype m[e]).1
    ((MonoidHom.snd (GL A ℝ) (GL D ℝ)).comp (leviBlocks e)) (contMDiff_leviBlocks e).snd
    TD (fun g ↦ congrArg Prod.snd (leviBlocks_val e g)) X
  exact Prod.ext (congrArg Matrix.trace hA) (congrArg Matrix.trace hD)

theorem trace_typeABlock_lie_ad (e : J ≃ A ⊕ D) (X : L[e]) :
    LinearMap.trace ℝ L[e] (LieAlgebra.ad ℝ L[e] X) =
      (Fintype.card D : ℝ) * (blockTraceDifferential e X).1 -
        (Fintype.card A : ℝ) * (blockTraceDifferential e X).2 := by
  obtain ⟨E, hE⟩ := exists_typeAParabolicLieAlgebraEquiv m[e]
  rw [← LinearMap.trace_conj' (LieAlgebra.ad ℝ L[e] X) E.toLinearEquiv,
    LieAlgebra.conj_ad_apply, trace_typeABlock_ad e]
  rw [hE X, blockTraceDifferential_eq_matrix]
  rfl

theorem halfModularDifferential_eq_halfRoot (e : J ≃ A ⊕ D) (X : L[e]) :
    scalarCharacterLieDifferential (halfModularCharacter : P[e] →* ℂˣ)
      (contMDiff_halfModularCharacter (I := I[e])) X =
        halfRootFunctional (A := A) (D := D) (blockTraceDifferential e X) := by
  have h := normalizedBlockCharacter_differential e (0 : (ℝ × ℝ) →ₗ[ℝ] ℂ) X
  rw [normalizedParameterDifferential_apply halfModularCharacter
    (contMDiff_halfModularCharacter (I := I[e])) (blockLog e) (contMDiff_blockLog e)] at h
  simpa using h

theorem two_re_halfModularDifferential_eq_trace_ad (e : J ≃ A ⊕ D) (X : L[e]) :
    2 * (scalarCharacterLieDifferential (halfModularCharacter : P[e] →* ℂˣ)
      (contMDiff_halfModularCharacter (I := I[e])) X).re =
        LinearMap.trace ℝ L[e] (LieAlgebra.ad ℝ L[e] X) := by
  rw [halfModularDifferential_eq_halfRoot, trace_typeABlock_lie_ad]
  obtain ⟨x,y⟩ := blockTraceDifferential e X
  rw [halfRootFunctional_apply, Complex.ofReal_re]
  ring

end ClassicalFPP.MatrixNormalization
