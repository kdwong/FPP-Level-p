import ClassicalFPP.NestedBlockParabolic
import ClassicalFPP.ProductModularCharacter

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

open Matrix MeasureTheory Langlands.RealCoveringGroups
open scoped Matrix.Norms.Operator NNReal ENNReal

namespace ClassicalFPP.MatrixNormalization

attribute [local instance] locallyCompactSpace_typeAGeneralLinear locallyCompactSpace_typeAParabolic
  locallyCompactSpace_nestedBlockParabolic secondCountableTopology_nestedBlockParabolic
  secondCountableTopology_typeAGeneralLinear

private local instance modularParabolicSecondCountable
    {I : Type*} [Fintype I] [LinearOrder I] (m : I → ℤ) :
    SecondCountableTopology (cocharacterMatrixStabilizer (B := ℝ) m) :=
  TopologicalSpace.Subtype.secondCountableTopology _

private def linearMultiplicativeEquiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : E ≃ₗ[ℝ] E) : Multiplicative E ≃ₜ* Multiplicative E where
  toFun x := Multiplicative.ofAdd (F x.toAdd)
  invFun x := Multiplicative.ofAdd (F.symm x.toAdd)
  left_inv _ := F.symm_apply_apply _
  right_inv _ := F.apply_symm_apply _
  map_mul' x y := F.map_add x.toAdd y.toAdd
  continuous_toFun := F.toContinuousLinearEquiv.continuous
  continuous_invFun := F.symm.toContinuousLinearEquiv.continuous

variable {J A D B C : Type*} [Fintype J] [LinearOrder J]
  [Fintype A] [LinearOrder A] [Fintype D] [LinearOrder D]
  [Fintype B] [LinearOrder B] [Fintype C] [LinearOrder C]

local notation "P[" e "]" => cocharacterMatrixStabilizer (B := ℝ) (typeATwoBlockWeights (e))
local notation "L[" e "]" => typeAParabolicLeviSubgroup (typeATwoBlockWeights (e))
local notation "N[" e "," f "]" => ↥(nestedBlockParabolic (e) (f))
local notation "Q[" f "]" => GL A ℝ × P[f]
local notation "U" => Multiplicative (Matrix A D ℝ)

/-- The outer rectangular radical has trivial modular character in the nested parabolic. -/
theorem modularCharacter_nestedBlockRadical (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) (X : U) :
    Measure.modularCharacter (nestedBlockRadical e f X) = 1 := by
  let a : GL A ℝ := ⟨-1, -1, by simp, by simp⟩
  let l := nestedBlockSection e f (a,1)
  have hX : Multiplicative.ofAdd (typeATwoBlockRadicalLinearEquiv a (1 : GL D ℝ) X.toAdd) = X⁻¹ := by
    apply Multiplicative.toAdd.injective
    change (-1 : Matrix A A ℝ) * X.toAdd * (1 : Matrix D D ℝ) = -X.toAdd
    simp
  have h : l * nestedBlockRadical e f X =
      nestedBlockRadical e f (Multiplicative.ofAdd
        (typeATwoBlockRadicalLinearEquiv a (1 : GL D ℝ) X.toAdd)) * l := by
    apply Subtype.ext
    exact typeATwoBlockRadicalLinearEquiv_mul e a 1 X
  rw [hX, map_inv] at h
  apply modularCharacter_eq_one_of_conjugate_inv (nestedBlockRadical e f X) l
  change l * nestedBlockRadical e f X * l⁻¹ = _
  rw [h, mul_inv_cancel_right]

/-- Comparison on the same original block-diagonal section, with the common outer Haar factor. -/
theorem modularCharacter_nestedBlockSection (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) (q : Q[f]) :
    Measure.modularCharacter (nestedBlockSection e f q) =
      Measure.modularCharacter (nestedBlockSection e f q).val * Measure.modularCharacter q.2 := by
  borelize U (GL A ℝ) (GL D ℝ) (↥P[f]) (↥P[e]) (N[e,f])
  let r := typeAParabolicLeviRetraction (typeATwoBlockWeights e)
  let i : U →* P[e] := r.ker.subtype.comp
    (typeATwoBlockParabolicRadicalEquiv e).toMulEquiv.toMonoidHom
  let s : GL A ℝ × GL D ℝ →* P[e] :=
    (Subgroup.inclusion (show L[e] ≤ P[e] from inf_le_left)).comp
      (typeATwoBlockLeviMulEquiv e).toMonoidHom
  let E : U × (GL A ℝ × GL D ℝ) ≃ₜ P[e] :=
    ((typeATwoBlockParabolicRadicalEquiv e).toHomeomorph.prodCongr
      (typeATwoBlockLeviHomeomorph e)).trans
        (typeAParabolicSplitHomeomorph (typeATwoBlockWeights e))
  have hE (X : U) (p : GL A ℝ × GL D ℝ) : E (X,p) = i X * s p :=
    typeAParabolicSplitHomeomorph_apply (typeATwoBlockWeights e)
      (typeATwoBlockParabolicRadicalEquiv e X) (typeATwoBlockLeviMulEquiv e p)
  let F (p : GL A ℝ × GL D ℝ) :=
    linearMultiplicativeEquiv (typeATwoBlockRadicalLinearEquiv p.1 p.2)
  have hF (p : GL A ℝ × GL D ℝ) (X : U) : s p * i X = i (F p X) * s p :=
    typeATwoBlockRadicalLinearEquiv_mul e p.1 p.2 X
  have hc := modularCharacter_eq_haarChar_mul_of_split i s E hE F hF (q.1,q.2.val)
  rw [NormalizedParabolic.modularCharacter_prod,
    modularCharacter_typeAGeneralLinear_eq_one, modularCharacter_typeAGeneralLinear_eq_one,
    one_mul, mul_one] at hc
  have hc' : Measure.modularCharacter (nestedBlockSection e f q).val =
      mulEquivHaarChar (F (q.1,q.2.val)) := hc
  have hFn (p : Q[f]) (X : U) :
      nestedBlockSection e f p * nestedBlockRadical e f X =
        nestedBlockRadical e f (F (p.1,p.2.val) X) * nestedBlockSection e f p := by
    apply Subtype.ext
    exact typeATwoBlockRadicalLinearEquiv_mul e p.1 p.2.val X
  have hn := modularCharacter_eq_haarChar_mul_of_split
    (nestedBlockRadical e f) (nestedBlockSection e f)
    (nestedBlockSplitHomeomorph e f) (nestedBlockSplitHomeomorph_apply e f)
    (fun p : Q[f] ↦ F (p.1,p.2.val)) hFn q
  rw [NormalizedParabolic.modularCharacter_prod,
    modularCharacter_typeAGeneralLinear_eq_one, one_mul] at hn
  exact hn.trans (congrArg (fun t : ℝ≥0 ↦ t * Measure.modularCharacter q.2) hc'.symm)

/-- Modular characters multiply along the actual two successive block projections. -/
theorem modularCharacter_nestedBlockParabolic (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) (g : N[e,f]) :
    Measure.modularCharacter g =
      Measure.modularCharacter g.val * Measure.modularCharacter (nestedBlockProjection e f g).2 := by
  obtain ⟨⟨X,q⟩, rfl⟩ := (nestedBlockSplitHomeomorph e f).surjective g
  have ho : Measure.modularCharacter (nestedBlockRadical e f X).val = 1 :=
    modularCharacter_typeATwoBlockRadical_eq_one e (typeATwoBlockParabolicRadicalEquiv e X)
  simp only [nestedBlockSplitHomeomorph_apply, map_mul, Subgroup.coe_mul,
    nestedBlockProjection_radical, nestedBlockProjection_section, one_mul,
    modularCharacter_nestedBlockRadical, modularCharacter_nestedBlockSection, ho]

/-- The positive half-modular normalization is compatible with these actual induction stages. -/
theorem halfModularCharacter_nestedBlockParabolic (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) (g : N[e,f]) :
    (halfModularCharacter g : ℂˣ) =
      halfModularCharacter g.val * halfModularCharacter (nestedBlockProjection e f g).2 := by
  apply Units.ext
  simp only [halfModularCharacter_coe, Units.val_mul]
  rw [modularCharacter_nestedBlockParabolic, NNReal.coe_mul,
    Real.sqrt_mul (NNReal.coe_nonneg _), Complex.ofReal_mul]

end ClassicalFPP.MatrixNormalization
