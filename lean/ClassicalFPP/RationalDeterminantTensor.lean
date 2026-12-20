import ClassicalFPP.RationalExteriorPower
import ClassicalFPP.TopExteriorDeterminant
import ClassicalFPP.RationalPointSeparation
import Mathlib.LinearAlgebra.Dimension.Constructions

noncomputable section

open TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.RationalComodule

/-- The top exterior power, including the zeroth exterior power of the zero space. -/
abbrev DeterminantLine (W : Type*) [AddCommGroup W] [Module ℂ W] :=
  ⋀[ℂ]^(Module.finrank ℂ W) W

variable {B U V W : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

local instance determinantExteriorFinite {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] : FiniteDimensional ℂ (DeterminantLine E) :=
  Module.Finite.of_basis ((Module.finBasis ℂ E).exteriorPower (Module.finrank ℂ E))

local instance determinantTensorAddCommGroup :
    AddCommGroup (DeterminantLine U ⊗[ℂ] DeterminantLine V) := TensorProduct.addCommGroup

/-- The determinant line is one-dimensional, also when the original space is zero. -/
theorem determinantLine_finrank : Module.finrank ℂ (DeterminantLine W) = 1 := by
  rw [exteriorPower.finrank_eq, Nat.choose_self]

/-- A linear identification of two tensor determinant lines with a third determinant line. -/
def determinantTensorLinearEquiv :
    (DeterminantLine U ⊗[ℂ] DeterminantLine V) ≃ₗ[ℂ] DeterminantLine W :=
  Classical.choice (FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by
    rw [Module.finrank_tensorProduct, determinantLine_finrank, determinantLine_finrank,
      determinantLine_finrank, one_mul]))

/-- The actual rational determinant coaction. -/
abbrev determinantLineCoaction (c : TauCeti.Comodule ℂ B W) :
    TauCeti.Comodule ℂ B (DeterminantLine W) :=
  exteriorPowerComodule c (Module.finrank ℂ W)

theorem determinantLine_atPoint (c : TauCeti.Comodule ℂ B W)
    (p : B →ₐ[ℂ] ℂ) (x : DeterminantLine W) :
    atPoint p (determinantLineCoaction c) x = (atPoint p c).det • x := by
  rw [determinantLineCoaction, exteriorPower_atPoint, topExteriorMap_eq_det]
  rfl

/-- The determinant formula with a prescribed top degree. -/
theorem topExterior_atPoint_of_finrank_eq (c : TauCeti.Comodule ℂ B W)
    (n : ℕ) (hn : Module.finrank ℂ W = n) (p : B →ₐ[ℂ] ℂ) (x : ⋀[ℂ]^n W) :
    atPoint p (exteriorPowerComodule c n) x = (atPoint p c).det • x := by
  subst n
  exact determinantLine_atPoint c p x

/-- The actual tensor coaction on two determinant lines. -/
abbrev determinantTensorCoaction (cU : TauCeti.Comodule ℂ B U) (cV : TauCeti.Comodule ℂ B V) :
    TauCeti.Comodule ℂ B (DeterminantLine U ⊗[ℂ] DeterminantLine V) :=
  letI := determinantLineCoaction cU
  letI := determinantLineCoaction cV
  tensor ℂ B (DeterminantLine U) (DeterminantLine V)

set_option backward.isDefEq.respectTransparency false in
/-- A multiplicative determinant identity makes every linear identification of the actual
determinant lines rational. No determinant action is discarded. -/
theorem determinantTensorLinearEquiv_colinear (hB : AlgebraicPointsSeparate B)
    (cU : TauCeti.Comodule ℂ B U) (cV : TauCeti.Comodule ℂ B V) (cW : TauCeti.Comodule ℂ B W)
    (hdet : ∀ p : B →ₐ[ℂ] ℂ, (atPoint p cU).det * (atPoint p cV).det = (atPoint p cW).det) :
    (determinantTensorLinearEquiv (U := U) (V := V) (W := W)).toLinearMap.rTensor B ∘ₗ
        (determinantTensorCoaction cU cV).coact =
      (determinantLineCoaction cW).coact ∘ₗ
        (determinantTensorLinearEquiv (U := U) (V := V) (W := W)).toLinearMap := by
  apply colinear_of_algebraicPoints hB
    (c := determinantTensorCoaction cU cV) (d := determinantLineCoaction cW)
    (determinantTensorLinearEquiv (U := U) (V := V) (W := W)).toLinearMap
  intro p z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add z t hz ht => simp only [map_add, hz, ht]
  | tmul x y =>
    rw [show atPoint p (determinantTensorCoaction cU cV) (x ⊗ₜ[ℂ] y) =
      atPoint p (determinantLineCoaction cU) x ⊗ₜ[ℂ]
        atPoint p (determinantLineCoaction cV) y from atPoint_tensor p _ _ x y]
    rw [determinantLine_atPoint, determinantLine_atPoint, determinantLine_atPoint,
      TensorProduct.smul_tmul_smul, map_smul, hdet]

end ClassicalFPP.RationalComodule
