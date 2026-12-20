import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAUpperTriangularLogDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRankOneAdjointRotation

/-! The actual triangular tangent space for the real two-line factor,
its Cartan, upper-root and central directions, and the split logarithm. -/

noncomputable section
open Matrix Module Langlands.RealCoveringGroups
open scoped Manifold ContDiff Matrix.Norms.Operator LieGroup

set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ
local notation "G₂" => Matrix.GeneralLinearGroup (Fin 2) ℝ
local notation "B₂" => typeAUpperTriangularSubgroup (Fin 2)
local notation "T₂" => Matrix.blockTriangularSubalgebra ℝ ℝ (id : Fin 2 → Fin 2)
local notation "I_G" => 𝓘(ℝ, M₂)
local notation "I_B" => 𝓘(ℝ, ↥T₂)
local notation "D" => LieGroups.unitsLieAlgebraEquiv (A := M₂)

local instance twoLineTriangularComplete : CompleteSpace ↥T₂ :=
  FiniteDimensional.complete ℝ _

local instance twoLineTriangularAtlas : ChartedSpace ↥T₂ B₂ :=
  typeAUpperTriangularChartedSpace

local instance twoLineTriangularLieGroup : LieGroup I_B ∞ B₂ :=
  lieGroup_typeAUpperTriangular

/-- Triangular matrix coordinates come from the actual inclusion differential. -/
theorem exists_twoLineBorelCoordinates :
    ∃ q : GroupLieAlgebra I_B B₂ ≃ₗ[ℝ] ↥T₂,
      ∀ Y, (q Y : M₂) = D (mfderiv I_B I_G (B₂).subtype 1 Y) := by
  let e := typeAUpperTriangularUnitsEquiv (J := Fin 2)
  have he : IsLocalDiffeomorph I_B I_B ∞ (e.symm : B₂ → (↥T₂)ˣ) :=
    localHomeomorphPullback_isLocalDiffeomorph
      (typeAUpperTriangularUnitsHomeomorph (J := Fin 2)).symm.isLocalHomeomorph
  let d := mfderiv I_B I_B e.symm (1 : B₂)
  have hd : Function.Bijective d := (he.mfderivToContinuousLinearEquiv (by simp) 1).bijective
  let F : GroupLieAlgebra I_B (↥T₂)ˣ ≃L[ℝ] ↥T₂ := LieGroups.lieAlgebraModelEquiv
  let q : GroupLieAlgebra I_B B₂ ≃ₗ[ℝ] ↥T₂ :=
    (LinearEquiv.ofBijective d.toLinearMap hd).trans F.toLinearEquiv
  refine ⟨q, fun Y ↦ ?_⟩
  let u := Units.map (T₂).val.toMonoidHom
  obtain ⟨hu, hdu⟩ := contMDiff_units_map_and_differential (T₂).val
  have hfun : u ∘ e.symm = ((B₂).subtype : B₂ → G₂) :=
    funext fun g ↦ congrArg Subtype.val (e.apply_symm_apply g)
  have hc := mfderiv_comp_apply_of_eq (f := e.symm) (g := u) (x := (1 : B₂))
    (hu.mdifferentiableAt (by simp)) (he.contMDiff.mdifferentiableAt (by simp)) e.symm.map_one Y
  rw [hfun] at hc
  change (F (d Y) : M₂) = D (mfderiv I_B I_G (B₂).subtype 1 Y)
  rw [hc]
  exact (hdu (d Y)).symm

def twoLineBorelCoordinates : GroupLieAlgebra I_B B₂ ≃ₗ[ℝ] ↥T₂ :=
  exists_twoLineBorelCoordinates.choose

theorem twoLineBorelCoordinates_matrix (Y : GroupLieAlgebra I_B B₂) :
    (twoLineBorelCoordinates Y : M₂) = D (mfderiv I_B I_G (B₂).subtype 1 Y) :=
  exists_twoLineBorelCoordinates.choose_spec Y

def twoLineCartanMatrix : ↥T₂ := ⟨!![1, 0; 0, -1], by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num at *⟩

def twoLineUpperMatrix : ↥T₂ := ⟨!![0, 1; 0, 0], by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num at *⟩

def twoLineCartanTangent : GroupLieAlgebra I_B B₂ :=
  twoLineBorelCoordinates.symm twoLineCartanMatrix

def twoLineUpperTangent : GroupLieAlgebra I_B B₂ :=
  twoLineBorelCoordinates.symm twoLineUpperMatrix

def twoLineCentralTangent : GroupLieAlgebra I_B B₂ :=
  twoLineBorelCoordinates.symm 1

theorem twoLineCartanTangent_matrix :
    D (mfderiv I_B I_G (B₂).subtype 1 twoLineCartanTangent) = !![1, 0; 0, -1] := by
  rw [← twoLineBorelCoordinates_matrix]
  exact congrArg Subtype.val (twoLineBorelCoordinates.apply_symm_apply twoLineCartanMatrix)

theorem twoLineUpperTangent_matrix :
    D (mfderiv I_B I_G (B₂).subtype 1 twoLineUpperTangent) = !![0, 1; 0, 0] := by
  rw [← twoLineBorelCoordinates_matrix]
  exact congrArg Subtype.val (twoLineBorelCoordinates.apply_symm_apply twoLineUpperMatrix)

theorem twoLineCentralTangent_matrix :
    D (mfderiv I_B I_G (B₂).subtype 1 twoLineCentralTangent) = 1 := by
  rw [← twoLineBorelCoordinates_matrix]
  exact congrArg Subtype.val (twoLineBorelCoordinates.apply_symm_apply 1)

/-- The actual Borel tangent space is the direct sum of the Cartan,
upper-root and scalar directions; the displayed coefficients are explicit. -/
theorem twoLineBorel_tangent_decomposition (Y : GroupLieAlgebra I_B B₂) :
    let X : M₂ := twoLineBorelCoordinates Y
    Y = ((X 0 0 - X 1 1) / 2) • twoLineCartanTangent +
      X 0 1 • twoLineUpperTangent + ((X 0 0 + X 1 1) / 2) • twoLineCentralTangent := by
  intro X
  apply twoLineBorelCoordinates.injective
  simp only [map_add, map_smul, twoLineCartanTangent, twoLineUpperTangent,
    twoLineCentralTangent, LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  have h10 : X 1 0 = 0 := (twoLineBorelCoordinates Y).property (by decide : (0 : Fin 2) < 1)
  change X = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twoLineCartanMatrix, twoLineUpperMatrix, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply, h10] <;> ring

/-- The original split logarithm has the expected value on all three
actual triangular tangent directions. -/
theorem twoLineBorel_log_differentials :
    mfderiv I_B 𝓘(ℝ, Fin 2 → ℝ) (fun b : B₂ ↦ (typeAUpperTriangularLog b).toAdd) 1
        twoLineCartanTangent = ![1, -1] ∧
    mfderiv I_B 𝓘(ℝ, Fin 2 → ℝ) (fun b : B₂ ↦ (typeAUpperTriangularLog b).toAdd) 1
        twoLineUpperTangent = 0 ∧
    mfderiv I_B 𝓘(ℝ, Fin 2 → ℝ) (fun b : B₂ ↦ (typeAUpperTriangularLog b).toAdd) 1
        twoLineCentralTangent = (fun _ : Fin 2 ↦ (1 : ℝ)) := by
  constructor
  · funext i
    rw [mfderiv_typeAUpperTriangularLog_apply]
    change D (mfderiv I_B I_G (B₂).subtype 1 twoLineCartanTangent) i i = _
    rw [twoLineCartanTangent_matrix]
    fin_cases i <;> rfl
  constructor
  · funext i
    rw [mfderiv_typeAUpperTriangularLog_apply]
    change D (mfderiv I_B I_G (B₂).subtype 1 twoLineUpperTangent) i i = _
    rw [twoLineUpperTangent_matrix]
    fin_cases i <;> rfl
  · funext i
    rw [mfderiv_typeAUpperTriangularLog_apply]
    change D (mfderiv I_B I_G (B₂).subtype 1 twoLineCentralTangent) i i = _
    rw [twoLineCentralTangent_matrix]
    simp

/-- In the actual units tangent coordinates, the group adjoint action
is literal matrix conjugation. -/
theorem twoLine_units_adjoint_matrix (g : G₂) (X : GroupLieAlgebra I_G G₂) :
    D (LieGroups.lieAdjoint (I := I_G) g X) = g.val * D X * g.inv := by
  let inc : G₂ → M₂ := Units.val
  let L : M₂ →L[ℝ] M₂ :=
    ((LinearMap.mulRight ℝ g.inv).comp (LinearMap.mulLeft ℝ g.val)).toContinuousLinearMap
  have hi : ContMDiff I_G I_G ∞ inc := Units.contMDiff_val
  have hc := LieGroups.contMDiff_conjugation (I := I_G) g
  have heq : inc ∘ (MulAut.conj g : G₂ → G₂) = L ∘ inc := by funext h; rfl
  have hl := mfderiv_comp_apply_of_eq (1 : G₂)
    (hi.mdifferentiableAt (x := (1 : G₂)) (by simp))
    (hc.mdifferentiableAt (x := (1 : G₂)) (by simp)) (by simp : MulAut.conj g 1 = 1) X
  have hr := mfderiv_comp_apply (1 : G₂) L.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
    (hi.mdifferentiableAt (x := (1 : G₂)) (by simp)) X
  rw [L.hasFDerivAt.hasMFDerivAt.mfderiv] at hr
  rw [← LieGroups.units_lieAlgebraModelEquiv_eq_mfderiv_val] at hl hr
  change D (LieGroups.lieAdjoint (I := I_G) g X) = L (D X)
  exact hl.symm.trans
    ((congrArg (fun f : G₂ → M₂ ↦ mfderiv I_G I_G f 1 X) heq).trans hr)

/-- Every original group element fixes the scalar Borel direction. -/
theorem twoLineCentralTangent_adjoint_fixed (g : G₂) :
    LieGroups.lieAdjoint (I := I_G) g
      (mfderiv I_B I_G (B₂).subtype 1 twoLineCentralTangent) =
        mfderiv I_B I_G (B₂).subtype 1 twoLineCentralTangent := by
  let Z : GroupLieAlgebra I_G G₂ := mfderiv I_B I_G (B₂).subtype 1 twoLineCentralTangent
  change LieGroups.lieAdjoint (I := I_G) g Z = Z
  apply (D).injective
  change D (LieGroups.lieAdjoint (I := I_G) g Z) = D Z
  rw [twoLine_units_adjoint_matrix]
  have hZ : D Z = 1 := twoLineCentralTangent_matrix
  rw [hZ, mul_one]
  exact g.val_inv

end ClassicalFPP.SectionFour
