import ClassicalFPP.ProductTangentSpan
import ClassicalFPP.NestedInducingEvaluation
import ClassicalFPP.NestedCompactStages

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 100000

open Matrix Langlands.RealCoveringGroups
open scoped Matrix.Norms.Operator ContDiff Manifold

namespace ClassicalFPP.MatrixNormalization

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] nestedLeviStageChartedSpace lieGroup_nestedLeviStage
  twoBlockLeviCompactChartedSpaceAll lieGroup_twoBlockLeviCompactAll
  compactSpace_orthogonalAll compactSpace_twoBlockLeviCompactAll
  locallyCompactSpace_nestedLeviStage secondCountableTopology_nestedLeviStage
  locallyCompactSpace_typeAParabolic locallyCompactSpace_typeAGeneralLinear
  secondCountableTopology_typeAGeneralLinear

private local instance tangentParabolicChart {I : Type*} [Fintype I] [LinearOrder I] (m : I → ℤ) :
    ChartedSpace ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -m i))
      (cocharacterMatrixStabilizer (B := ℝ) m) := typeAParabolicChartedSpace m

private local instance tangentParabolicLie {I : Type*} [Fintype I] [LinearOrder I] (m : I → ℤ) :
    LieGroup 𝓘(ℝ, ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -m i))) ∞
      (cocharacterMatrixStabilizer (B := ℝ) m) := lieGroup_typeAParabolic m

private local instance tangentLeviChart {I : Type*} [Fintype I] [LinearOrder I] (m : I → ℤ) :
    ChartedSpace ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -m i) ⊓
      Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -(-m i)))
      (typeAParabolicLeviSubgroup m) := typeAParabolicLeviChartedSpace m

private local instance tangentLeviLie {I : Type*} [Fintype I] [LinearOrder I] (m : I → ℤ) :
    LieGroup 𝓘(ℝ, ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -m i) ⊓
      Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -(-m i)))) ∞
      (typeAParabolicLeviSubgroup m) := lieGroup_typeAParabolicLevi m

private local instance tangentParabolicComplete {I : Type*} [Fintype I] [LinearOrder I]
    (m : I → ℤ) : CompleteSpace ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -m i)) :=
  FiniteDimensional.complete ℝ _

private local instance tangentLeviComplete {I : Type*} [Fintype I] [LinearOrder I]
    (m : I → ℤ) : CompleteSpace ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -m i) ⊓
      Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -(-m i))) :=
  FiniteDimensional.complete ℝ _

private local instance tangentOrthogonalChart {I : Type*} [Fintype I] [LinearOrder I] :
    ChartedSpace ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so I ℝ))
      (typeAGeneralLinearOrthogonalSubgroup I) := orthogonalChartedSpaceAll

private local instance tangentOrthogonalLie {I : Type*} [Fintype I] [LinearOrder I] :
    LieGroup 𝓘(ℝ, ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so I ℝ))) ∞
      (typeAGeneralLinearOrthogonalSubgroup I) := lieGroup_orthogonalAll

private local instance tangentOrthogonalComplete {I : Type*} [Fintype I] [LinearOrder I] :
    CompleteSpace ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so I ℝ)) :=
  FiniteDimensional.complete ℝ _

variable {J A D B C : Type*} [Fintype J] [LinearOrder J]
  [Fintype A] [LinearOrder A] [Fintype D] [LinearOrder D]
  [Fintype B] [LinearOrder B] [Fintype C] [LinearOrder C]

local notation "m[" e "]" => typeATwoBlockWeights (e)
local notation "n[" e "," f "]" => nestedBlockWeights (e) (f)
local notation "P[" e "]" => cocharacterMatrixStabilizer (B := ℝ) m[e]
local notation "L[" e "]" => typeAParabolicLeviSubgroup m[e]
local notation "K[" X "]" => typeAGeneralLinearOrthogonalSubgroup (X)
local notation "M[" e "]" => (K[J]).comap (L[e]).subtype
local notation "D[" e "," f "]" => matrixParabolicInLevi m[e] n[e,f]
local notation "T[" m "]" => ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -(m) i))
local notation "T_L[" e "]" => ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -m[e] i) ⊓
  Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -(-m[e] i)))
local notation "S[" X "]" => ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so (X) ℝ))
local notation "I_G[" X "]" => 𝓘(ℝ, Matrix (X) (X) ℝ)
local notation "I_O[" X "]" => 𝓘(ℝ, S[X])
local notation "I_P[" f "]" => 𝓘(ℝ, T[m[f]])
local notation "I_D[" f "]" => 𝓘(ℝ, Matrix A A ℝ × T[m[f]])
local notation "I_M" => 𝓘(ℝ, S[A] × S[D])
local notation "I_L[" e "]" => 𝓘(ℝ, T_L[e])

private theorem contMDiff_orthogonalSubtypeAll {X : Type*} [Fintype X] [LinearOrder X] :
    ContMDiff I_O[X] I_G[X] ∞ (K[X]).subtype :=
  TauCeti.Lie.contMDiff_of_continuous_monoidHom (I := I_O[X]) (I' := I_G[X])
    (K[X]).subtype continuous_subtype_val

/-- The original product orthogonal identification is smooth in both directions, including empty factors. -/
theorem contMDiff_twoBlockLeviCompactEquivAll (e : J ≃ A ⊕ D) :
    ContMDiff (I_O[A].prod I_O[D]) I_M ∞ (typeATwoBlockLeviCompactEquiv e) ∧
      ContMDiff I_M (I_O[A].prod I_O[D]) ∞ (typeATwoBlockLeviCompactEquiv e).symm :=
  ⟨TauCeti.Lie.contMDiff_of_continuous_monoidHom
      (I := I_O[A].prod I_O[D]) (I' := I_M)
      (typeATwoBlockLeviCompactEquiv e).toMulEquiv (typeATwoBlockLeviCompactEquiv e).continuous,
    TauCeti.Lie.contMDiff_of_continuous_monoidHom
      (I := I_M) (I' := I_O[A].prod I_O[D])
      (typeATwoBlockLeviCompactEquiv e).symm.toMulEquiv
      (typeATwoBlockLeviCompactEquiv e).symm.continuous⟩

theorem nestedLeviStageEquiv_inclusion (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    (D[e,f]).subtype.comp (nestedLeviStageEquiv e f).toMulEquiv.toMonoidHom =
      (typeATwoBlockLeviMulEquiv e).toMonoidHom.comp
        ((MonoidHom.id (GL A ℝ)).prodMap (P[f]).subtype) := rfl

theorem twoBlockLeviCompactEquiv_inclusion (e : J ≃ A ⊕ D) :
    (M[e]).subtype.comp (typeATwoBlockLeviCompactEquiv e).toMulEquiv.toMonoidHom =
      (typeATwoBlockLeviMulEquiv e).toMonoidHom.comp
        ((K[A]).subtype.prodMap (K[D]).subtype) := rfl

set_option maxHeartbeats 500000 in
/-- The actual intermediate parabolic and original compact Levi span the original outer Levi tangent algebra. -/
theorem surjective_nestedLeviCompact_tangentSum (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    Function.Surjective
      ((mfderiv I_D[f] I_L[e] ((D[e,f]).subtype : D[e,f] → L[e]) 1).coprod
        (mfderiv I_M I_L[e] ((M[e]).subtype : M[e] → L[e]) 1)) := by
  have hP := (contMDiff_typeAParabolic_typeAParabolicLevi_subtype m[f]).1
  have hOA := contMDiff_orthogonalSubtypeAll (X := A)
  have hOD := contMDiff_orthogonalSubtypeAll (X := D)
  let up := (MonoidHom.id (GL A ℝ)).prodMap (P[f]).subtype
  let uk := (K[A]).subtype.prodMap (K[D]).subtype
  have hup : ContMDiff (I_G[A].prod I_P[f]) (I_G[A].prod I_G[D]) ∞ up :=
    contMDiff_id.prodMap hP
  have huk : ContMDiff (I_O[A].prod I_O[D]) (I_G[A].prod I_G[D]) ∞ uk :=
    hOA.prodMap hOD
  have hs := surjective_productParabolicCompact_tangentSum (P[f]).subtype hP
    (K[A]).subtype hOA (K[D]).subtype hOD
    (surjective_weightedParabolicOrthogonal_tangentSum m[f])
  have hEL := contMDiff_typeATwoBlockLeviMulEquiv e
  have hED : ContMDiff (I_G[A].prod I_P[f]) I_D[f] ∞ (nestedLeviStageEquiv e f) ∧
      ContMDiff I_D[f] (I_G[A].prod I_P[f]) ∞ (nestedLeviStageEquiv e f).symm := by
    simpa only [modelWithCornersSelf_prod] using contMDiff_nestedLeviStageEquiv e f
  have hEM := contMDiff_twoBlockLeviCompactEquivAll e
  let EL := LieGroups.equivLieEquiv (typeATwoBlockLeviMulEquiv e) hEL.1 hEL.2
  let ED := LieGroups.equivLieEquiv (nestedLeviStageEquiv e f).toMulEquiv hED.1 hED.2
  let EM := LieGroups.equivLieEquiv (typeATwoBlockLeviCompactEquiv e).toMulEquiv hEM.1 hEM.2
  have hd (Y : GroupLieAlgebra (I_G[A].prod I_P[f]) (GL A ℝ × P[f])) :
      LieGroups.homLieDifferential (I := I_D[f]) (J := I_L[e]) (D[e,f]).subtype (ED Y) =
      EL (LieGroups.homLieDifferential (I := I_G[A].prod I_P[f])
        (J := I_G[A].prod I_G[D]) up Y) := by
    have h₁ := DFunLike.congr_fun (LieGroups.homLieDifferential_comp
      (nestedLeviStageEquiv e f).toMulEquiv.toMonoidHom (D[e,f]).subtype
      hED.1 (contMDiff_nestedLeviStage_subtype e f)) Y
    have h₂ := DFunLike.congr_fun (LieGroups.homLieDifferential_comp
      up (typeATwoBlockLeviMulEquiv e).toMonoidHom hup hEL.1) Y
    rw [nestedLeviStageEquiv_inclusion e f] at h₁
    exact h₁.symm.trans h₂
  have hk (Z : GroupLieAlgebra (I_O[A].prod I_O[D]) (K[A] × K[D])) :
      LieGroups.homLieDifferential (I := I_M) (J := I_L[e]) (M[e]).subtype (EM Z) =
      EL (LieGroups.homLieDifferential (I := I_O[A].prod I_O[D])
        (J := I_G[A].prod I_G[D]) uk Z) := by
    have h₁ := DFunLike.congr_fun (LieGroups.homLieDifferential_comp
      (typeATwoBlockLeviCompactEquiv e).toMulEquiv.toMonoidHom (M[e]).subtype
      hEM.1 (contMDiff_twoBlockCompactMaps e).2.1) Z
    have h₂ := DFunLike.congr_fun (LieGroups.homLieDifferential_comp
      uk (typeATwoBlockLeviMulEquiv e).toMonoidHom huk hEL.1) Z
    rw [twoBlockLeviCompactEquiv_inclusion e] at h₁
    exact h₁.symm.trans h₂
  intro X
  obtain ⟨⟨Y,Z⟩, hYZ⟩ := hs (EL.symm X)
  refine ⟨(ED Y, EM Z), ?_⟩
  change LieGroups.homLieDifferential (I := I_D[f]) (J := I_L[e]) (D[e,f]).subtype (ED Y) +
    LieGroups.homLieDifferential (I := I_M) (J := I_L[e]) (M[e]).subtype (EM Z) = X
  rw [hd, hk, ← map_add]
  exact (congrArg EL hYZ).trans (EL.apply_symm_apply X)

end ClassicalFPP.MatrixNormalization
