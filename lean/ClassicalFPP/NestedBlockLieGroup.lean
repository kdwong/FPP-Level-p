import ClassicalFPP.NestedBlockFlag
import ClassicalFPP.NestedBlockCharacters
import ClassicalFPP.TypeABlockDifferential

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

open Matrix Langlands.RealCoveringGroups ClassicalFPP.NormalizedParabolic
open scoped Matrix.Norms.Operator ContDiff Manifold

namespace ClassicalFPP.MatrixNormalization

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] locallyCompactSpace_nestedBlockParabolic
  secondCountableTopology_nestedBlockParabolic locallyCompactSpace_typeAParabolic

private local instance matrixParabolicChart {I : Type*} [Fintype I] [LinearOrder I] (m : I → ℤ) :
    ChartedSpace ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -m i))
      (cocharacterMatrixStabilizer (B := ℝ) m) := typeAParabolicChartedSpace m

private local instance matrixParabolicLie {I : Type*} [Fintype I] [LinearOrder I] (m : I → ℤ) :
    LieGroup 𝓘(ℝ, ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -m i))) ∞
      (cocharacterMatrixStabilizer (B := ℝ) m) := lieGroup_typeAParabolic m

private local instance matrixParabolicComplete {I : Type*} [Fintype I] [LinearOrder I] (m : I → ℤ) :
    CompleteSpace ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -m i)) :=
  FiniteDimensional.complete ℝ _

variable {J A D B C : Type*} [Fintype J] [LinearOrder J]
  [Fintype A] [LinearOrder A] [Fintype D] [LinearOrder D]
  [Fintype B] [LinearOrder B] [Fintype C] [LinearOrder C]

local notation "P[" e "]" => cocharacterMatrixStabilizer (B := ℝ) (typeATwoBlockWeights (e))
local notation "N[" e "," f "]" => ↥(nestedBlockParabolic (e) (f))
local notation "T[" e "]" => ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -typeATwoBlockWeights (e) i))
local notation "T[" e "," f "]" => ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i ↦ -nestedBlockWeights (e) (f) i))
local notation "I[" e "]" => 𝓘(ℝ, T[e])
local notation "I[" e "," f "]" => 𝓘(ℝ, T[e,f])
local notation "Q[" f "]" => GL A ℝ × P[f]
local notation "I_Q[" f "]" => (𝓘(ℝ, Matrix A A ℝ)).prod I[f]
local notation "j[" e "," f "]" =>
  (P[e]).subtype.comp (nestedBlockParabolic (e) (f)).subtype

/-- The original three-block matrix atlas, transported by the identity on ambient matrices. -/
@[instance_reducible]
def nestedBlockChartedSpace (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) : ChartedSpace T[e,f] N[e,f] :=
  localHomeomorphPullbackChartedSpace (V := T[e,f])
    (nestedBlockFlagEquiv e f).toHomeomorph.isLocalHomeomorph

theorem lieGroup_nestedBlock (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    letI : ChartedSpace T[e,f] N[e,f] := nestedBlockChartedSpace e f
    LieGroup I[e,f] ∞ N[e,f] := by
  letI := nestedBlockChartedSpace e f
  exact localHomeomorphPullback_lieGroup (V := T[e,f])
    (nestedBlockFlagEquiv e f).toMulEquiv.toMonoidHom
    (nestedBlockFlagEquiv e f).toHomeomorph.isLocalHomeomorph

attribute [local instance] nestedBlockChartedSpace lieGroup_nestedBlock

theorem contMDiff_nestedBlockFlagEquiv (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    ContMDiff I[e,f] I[e,f] ∞ (nestedBlockFlagEquiv e f) ∧
      ContMDiff I[e,f] I[e,f] ∞ (nestedBlockFlagEquiv e f).symm :=
  ⟨TauCeti.Lie.contMDiff_of_continuous_monoidHom
      (nestedBlockFlagEquiv e f).toMulEquiv (nestedBlockFlagEquiv e f).continuous,
    TauCeti.Lie.contMDiff_of_continuous_monoidHom
      (nestedBlockFlagEquiv e f).symm.toMulEquiv (nestedBlockFlagEquiv e f).symm.continuous⟩

/-- Smoothness into the original nested subgroup is smoothness of its ambient matrix. -/
theorem contMDiff_into_nestedBlock_iff
    {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
    (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) (h : X → N[e,f]) :
    ContMDiff I I[e,f] ∞ h ↔
      ContMDiff I 𝓘(ℝ, Matrix J J ℝ) ∞ (fun x ↦ (h x).val.val.val) := by
  constructor
  · intro hh
    exact (contMDiff_into_typeAParabolic_iff (nestedBlockWeights e f)
      ((nestedBlockFlagEquiv e f) ∘ h)).mp ((contMDiff_nestedBlockFlagEquiv e f).1.comp hh)
  · intro hh
    have he := (contMDiff_into_typeAParabolic_iff (nestedBlockWeights e f)
      ((nestedBlockFlagEquiv e f) ∘ h)).mpr hh
    exact ((contMDiff_nestedBlockFlagEquiv e f).2.comp he).congr
      (fun x ↦ (nestedBlockFlagEquiv e f).symm_apply_apply (h x))

theorem contMDiff_nestedBlock_inclusion (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    ContMDiff I[e,f] I[e] ∞ (nestedBlockParabolic e f).subtype :=
  TauCeti.Lie.contMDiff_of_continuous_monoidHom _ continuous_subtype_val

theorem contMDiff_nestedBlockProjection (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    ContMDiff I[e,f] I_Q[f] ∞ (nestedBlockProjection e f) :=
  TauCeti.Lie.contMDiff_of_continuous_monoidHom _ (continuous_nestedBlockProjection e f)

theorem contMDiff_nestedBlockSection (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    ContMDiff I_Q[f] I[e,f] ∞ (nestedBlockSection e f) := by
  have hs0 : Continuous (fun q : Q[f] ↦ nestedBlockSplitHomeomorph e f (1,q)) :=
    (nestedBlockSplitHomeomorph e f).continuous.comp (continuous_const.prodMk continuous_id)
  have hs : Continuous (nestedBlockSection e f) :=
    hs0.congr fun q ↦ by
        rw [nestedBlockSplitHomeomorph_apply, map_one, one_mul]
  exact TauCeti.Lie.contMDiff_of_continuous_monoidHom _ hs

/-- The tangent identification retains the differential of the original ambient inclusion. -/
theorem exists_nestedBlockLieAlgebraEquiv (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    ∃ E : GroupLieAlgebra I[e,f] N[e,f] ≃ₗ⁅ℝ⁆ T[e,f],
      ∀ X, (E X : Matrix J J ℝ) = LieGroups.unitsLieAlgebraEquiv
        (LieGroups.homLieDifferential (I := I[e,f]) (J := 𝓘(ℝ, Matrix J J ℝ)) j[e,f] X) := by
  obtain ⟨F, hF⟩ := exists_typeAParabolicLieAlgebraEquiv (nestedBlockWeights e f)
  let E := (LieGroups.equivLieEquiv (nestedBlockFlagEquiv e f).toMulEquiv
    (contMDiff_nestedBlockFlagEquiv e f).1 (contMDiff_nestedBlockFlagEquiv e f).2).trans F
  refine ⟨E, fun X ↦ ?_⟩
  have hc := LieGroups.homLieDifferential_comp (nestedBlockFlagEquiv e f).toMulEquiv.toMonoidHom
    (cocharacterMatrixStabilizer (B := ℝ) (nestedBlockWeights e f)).subtype
    (contMDiff_nestedBlockFlagEquiv e f).1
    (contMDiff_typeAParabolic_typeAParabolicLevi_subtype (nestedBlockWeights e f)).1
  have hcomp : (cocharacterMatrixStabilizer (B := ℝ) (nestedBlockWeights e f)).subtype.comp
      (nestedBlockFlagEquiv e f).toMulEquiv.toMonoidHom = j[e,f] := MonoidHom.ext fun _ ↦ rfl
  rw [hcomp] at hc
  exact (hF _).trans (congrArg LieGroups.unitsLieAlgebraEquiv (DFunLike.congr_fun hc X).symm)

theorem contMDiff_nestedBlockLog (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    ContMDiff I[e,f] 𝓘(ℝ, ℝ × (ℝ × ℝ)) ∞ (fun g ↦ (nestedBlockLog e f g).toAdd) :=
  (contMDiff_logAbsDet.comp (contMDiff_nestedBlockProjection e f).fst).prodMk_space
    ((contMDiff_blockLog f).comp (contMDiff_nestedBlockProjection e f).snd)

theorem contMDiff_normalizedNestedCharacter (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C)
    (ζ : (ℝ × (ℝ × ℝ)) →ₗ[ℝ] ℂ) :
    ContMDiff I[e,f] 𝓘(ℝ, ℂ) ∞
      (normalizedParameterCharacter halfModularCharacter (nestedBlockLog e f) ζ) := by
  rw [normalizedCharacter_eq_nestedParameterCharacter]
  exact contMDiff_parameterCharacter _ (contMDiff_nestedBlockLog e f) _

private theorem characterDifferential_mul (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C)
    (χ ψ : N[e,f] →* ℂˣ) (hχ : ContMDiff I[e,f] 𝓘(ℝ, ℂ) ∞ χ)
    (hψ : ContMDiff I[e,f] 𝓘(ℝ, ℂ) ∞ ψ) (X : GroupLieAlgebra I[e,f] N[e,f]) :
    scalarCharacterLieDifferential (χ * ψ) (hχ.mul hψ) X =
      scalarCharacterLieDifferential χ hχ X + scalarCharacterLieDifferential ψ hψ X := by
  have hm := (scalarCharacter_exp_hasDerivAt χ hχ X).mul
    (scalarCharacter_exp_hasDerivAt ψ hψ X)
  have hp := scalarCharacter_exp_hasDerivAt (χ * ψ) (hχ.mul hψ) X
  simpa only [zero_smul, lieGroupExp_zero, map_one, Units.val_one, mul_one, one_mul]
    using hp.unique hm

/-- The original normalized scalar differentials add through the actual two stage maps. -/
theorem normalizedNestedCharacter_stages_differential (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C)
    (ν μ : (ℝ × ℝ) →ₗ[ℝ] ℂ) (X : GroupLieAlgebra I[e,f] N[e,f]) :
    scalarCharacterLieDifferential
      (normalizedParameterCharacter halfModularCharacter (nestedBlockLog e f) (stagedBlockParameter ν μ))
      (contMDiff_normalizedNestedCharacter e f (stagedBlockParameter ν μ)) X =
    scalarCharacterLieDifferential
      (normalizedParameterCharacter halfModularCharacter (blockLog e) ν)
      (contMDiff_normalizedBlockCharacter e ν)
      (LieGroups.homLieDifferential (I := I[e,f]) (J := I[e]) (nestedBlockParabolic e f).subtype X) +
    scalarCharacterLieDifferential
      (normalizedParameterCharacter halfModularCharacter (blockLog f) μ)
      (contMDiff_normalizedBlockCharacter f μ)
      (LieGroups.homLieDifferential (I := I[e,f]) (J := I[f])
        ((MonoidHom.snd (GL A ℝ) P[f]).comp (nestedBlockProjection e f)) X) := by
  let χ := normalizedParameterCharacter halfModularCharacter (blockLog e) ν
  let ψ := normalizedParameterCharacter halfModularCharacter (blockLog f) μ
  let a := (nestedBlockParabolic e f).subtype
  let b := (MonoidHom.snd (GL A ℝ) P[f]).comp (nestedBlockProjection e f)
  have ha := contMDiff_nestedBlock_inclusion e f
  have hb := (contMDiff_nestedBlockProjection e f).snd
  have hχ := contMDiff_normalizedBlockCharacter e ν
  have hψ := contMDiff_normalizedBlockCharacter f μ
  have he : normalizedParameterCharacter halfModularCharacter (nestedBlockLog e f)
      (stagedBlockParameter ν μ) = (χ.comp a) * (ψ.comp b) :=
    MonoidHom.ext (normalizedCharacter_nestedBlock e f ν μ)
  change LieGroups.unitsLieAlgebraEquiv
    (LieGroups.homLieDifferential
      (normalizedParameterCharacter halfModularCharacter (nestedBlockLog e f) (stagedBlockParameter ν μ)) X) = _
  rw [he]
  change scalarCharacterLieDifferential ((χ.comp a) * (ψ.comp b))
    ((hχ.comp ha).mul (hψ.comp hb)) X = _
  rw [characterDifferential_mul e f (χ.comp a) (ψ.comp b) (hχ.comp ha) (hψ.comp hb)]
  exact congrArg₂ (· + ·)
    (congrArg LieGroups.unitsLieAlgebraEquiv
      (DFunLike.congr_fun (LieGroups.homLieDifferential_comp a χ ha hχ) X))
    (congrArg LieGroups.unitsLieAlgebraEquiv
      (DFunLike.congr_fun (LieGroups.homLieDifferential_comp b ψ hb hψ) X))

end ClassicalFPP.MatrixNormalization
