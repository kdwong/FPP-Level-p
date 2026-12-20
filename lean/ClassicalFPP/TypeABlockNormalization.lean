import ClassicalFPP.RealMatrixLogDet
import ClassicalFPP.ParabolicParameterDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeATwoBlockParabolicModular
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeATwoBlockLeviCharts

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open Matrix Langlands.RealCoveringGroups ClassicalFPP.NormalizedParabolic
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace ClassicalFPP.MatrixNormalization

variable {J A D : Type*} [Fintype J] [LinearOrder J]
  [Fintype A] [LinearOrder A] [Fintype D] [LinearOrder D]

local notation "m[" e "]" => typeATwoBlockWeights (e)
local notation "P[" e "]" => cocharacterMatrixStabilizer (B := ℝ) m[e]
local notation "T[" e "]" => ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i : J ↦ -m[e] i))
local notation "I[" e "]" => 𝓘(ℝ, T[e])

local instance parabolicChart (e : J ≃ A ⊕ D) : ChartedSpace T[e] P[e] :=
  typeAParabolicChartedSpace m[e]

local instance parabolicLie (e : J ≃ A ⊕ D) : LieGroup I[e] ∞ P[e] :=
  lieGroup_typeAParabolic m[e]

local instance parabolicComplete (e : J ≃ A ⊕ D) : CompleteSpace T[e] :=
  FiniteDimensional.complete ℝ _

local instance parabolicLocallyCompact (e : J ≃ A ⊕ D) : LocallyCompactSpace P[e] :=
  locallyCompactSpace_typeAParabolic m[e]

/-- The two original blocks of the actual Levi retraction. -/
def leviBlocks (e : J ≃ A ⊕ D) : P[e] →* GL A ℝ × GL D ℝ :=
  (typeATwoBlockLeviMulEquiv e).symm.toMonoidHom.comp (typeAParabolicLeviRetraction m[e])

theorem contMDiff_leviBlocks (e : J ≃ A ⊕ D) :
    ContMDiff I[e] (𝓘(ℝ, Matrix A A ℝ).prod 𝓘(ℝ, Matrix D D ℝ)) ∞ (leviBlocks e) := by
  let _ := typeAParabolicLeviChartedSpace m[e]
  exact (contMDiff_typeATwoBlockLeviMulEquiv e).2.comp
    (contMDiff_typeAParabolicLeviRetraction m[e])

/-- Logarithmic absolute determinants of the two actual Levi blocks. -/
def blockLog (e : J ≃ A ⊕ D) : P[e] →* Multiplicative (ℝ × ℝ) where
  toFun g := Multiplicative.ofAdd
    ((logAbsDet (leviBlocks e g).1).toAdd, (logAbsDet (leviBlocks e g).2).toAdd)
  map_one' := by apply Multiplicative.toAdd.injective; simp
  map_mul' g h := by
    apply Multiplicative.toAdd.injective
    change ((logAbsDet (leviBlocks e (g * h)).1).toAdd,
      (logAbsDet (leviBlocks e (g * h)).2).toAdd) = _
    simp only [map_mul, Prod.fst_mul, Prod.snd_mul, toAdd_mul]
    rfl

theorem blockLog_apply (e : J ≃ A ⊕ D) (g : P[e]) :
    (blockLog e g).toAdd =
      (Real.log (leviBlocks e g).1.val.det, Real.log (leviBlocks e g).2.val.det) := rfl

theorem contMDiff_blockLog (e : J ≃ A ⊕ D) :
    ContMDiff I[e] 𝓘(ℝ, ℝ × ℝ) ∞ (fun g ↦ (blockLog e g).toAdd) := by
  exact (contMDiff_logAbsDet.comp (contMDiff_leviBlocks e).fst).prodMk_space
    (contMDiff_logAbsDet.comp (contMDiff_leviBlocks e).snd)

/-- The real half-sum of roots on the two determinant coordinates. -/
def halfRootFunctional : (ℝ × ℝ) →ₗ[ℝ] ℂ :=
  ((Fintype.card D : ℝ) / 2) • ((Algebra.linearMap ℝ ℂ).comp (LinearMap.fst ℝ ℝ ℝ)) -
    ((Fintype.card A : ℝ) / 2) • ((Algebra.linearMap ℝ ℂ).comp (LinearMap.snd ℝ ℝ ℝ))

theorem halfRootFunctional_apply (x y : ℝ) :
    halfRootFunctional (A := A) (D := D) (x,y) =
      ((((Fintype.card D : ℝ) * x - (Fintype.card A : ℝ) * y) / 2 : ℝ) : ℂ) := by
  change (((Fintype.card D : ℝ) / 2 : ℝ) : ℂ) * (x : ℂ) -
    (((Fintype.card A : ℝ) / 2 : ℝ) : ℂ) * (y : ℂ) = _
  push_cast
  ring

theorem halfModularCharacter_eq_parameterCharacter (e : J ≃ A ⊕ D) :
    (halfModularCharacter : P[e] →* ℂˣ) =
      parameterCharacter (blockLog e) (halfRootFunctional (A := A) (D := D)) := by
  apply MonoidHom.ext
  intro g
  apply Units.ext
  rw [halfModularCharacter_typeATwoBlockParabolic e g, parameterCharacter_apply,
    blockLog_apply, halfRootFunctional_apply, Complex.ofReal_exp]
  rfl

theorem normalizedCharacter_eq_parameterCharacter (e : J ≃ A ⊕ D)
    (ν : (ℝ × ℝ) →ₗ[ℝ] ℂ) :
    normalizedParameterCharacter halfModularCharacter (blockLog e) ν =
      parameterCharacter (blockLog e) (ν + halfRootFunctional (A := A) (D := D)) := by
  rw [halfModularCharacter_eq_parameterCharacter e]
  apply MonoidHom.ext
  intro g
  apply Units.ext
  simp only [normalizedParameterCharacter, MonoidHom.mul_apply, Units.val_mul,
    parameterCharacter_apply, LinearMap.add_apply, Complex.exp_add]
  exact mul_comm _ _

theorem blockLog_comp_compact_eq_one (e : J ≃ A ⊕ D) :
    (blockLog e).comp (Subgroup.inclusion
      (show P[e] ⊓ typeAGeneralLinearOrthogonalSubgroup J ≤ P[e] from inf_le_left)) = 1 := by
  apply MonoidHom.ext
  intro c
  apply Multiplicative.toAdd.injective
  have hc : (c.val : GL J ℝ) ∈
      typeAParabolicLeviSubgroup m[e] ⊓ typeAGeneralLinearOrthogonalSubgroup J := by
    rw [← typeAParabolic_inf_orthogonal_eq_levi_inf m[e]]
    exact c.property
  let l : typeAParabolicLeviSubgroup m[e] := ⟨c.val, hc.1⟩
  have hr := DFunLike.congr_fun (typeAParabolicLeviRetraction_comp_inclusion m[e]) l
  have he : typeATwoBlockLeviMulEquiv e
      (leviBlocks e (Subgroup.inclusion inf_le_left c)) = l := by
    change typeATwoBlockLeviMulEquiv e
      ((typeATwoBlockLeviMulEquiv e).symm (typeAParabolicLeviRetraction m[e] _)) = l
    exact (MulEquiv.apply_symm_apply _ _).trans hr
  have ho := (typeATwoBlockLeviMulEquiv_mem_orthogonal_iff e _).mp
    (show (typeATwoBlockLeviMulEquiv e
      (leviBlocks e (Subgroup.inclusion inf_le_left c))).val ∈
        typeAGeneralLinearOrthogonalSubgroup J by rw [he]; exact hc.2)
  change ((logAbsDet _).toAdd, (logAbsDet _).toAdd) = (0,0)
  exact Prod.ext
    (logAbsDet_eq_zero_of_orthogonal _ ((Matrix.mem_orthogonalGroup_iff' A ℝ).mp
      ((mem_typeAGeneralLinearOrthogonalSubgroup _).mp ho.1)))
    (logAbsDet_eq_zero_of_orthogonal _ ((Matrix.mem_orthogonalGroup_iff' D ℝ).mp
      ((mem_typeAGeneralLinearOrthogonalSubgroup _).mp ho.2)))

theorem normalizedCharacter_comp_compact_eq_one (e : J ≃ A ⊕ D)
    (ν : (ℝ × ℝ) →ₗ[ℝ] ℂ) :
    (normalizedParameterCharacter halfModularCharacter (blockLog e) ν).comp
      (Subgroup.inclusion
        (show P[e] ⊓ typeAGeneralLinearOrthogonalSubgroup J ≤ P[e] from inf_le_left)) = 1 := by
  rw [normalizedCharacter_eq_parameterCharacter]
  exact parameterCharacter_comp _ _ _ (blockLog_comp_compact_eq_one e)

end ClassicalFPP.MatrixNormalization
