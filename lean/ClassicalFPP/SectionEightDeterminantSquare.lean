import ClassicalFPP.SectionEightCompactDeterminant
import ClassicalFPP.SectionEightDeterminantType
import ClassicalFPP.SectionSixBorelCharacterTangent

/-! The integral and half-integral determinant characters on the original compact group. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open RationalComodule SectionFive
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P}
  {n : ℕ} {t : ℤ}
local notation "A₁" => ℂ ⊗[ℝ] A

open Multiplicative
open private ClassicalFPP.SectionSix.groupLikeTangentHom
  from ClassicalFPP.SectionSixBorelCharacterTangent
namespace StarCoordinates
variable (C : StarCoordinates D n) (p : DefiningProjection P C.phi)
  {η : GroupLike ℂ (ℂ ⊗[ℝ] A)}

/-- The relation $η^2=\det^t$ on the compact group gives the
differential of the determinant character with exponent $t/2$. -/
theorem determinant_square_differential
    (h : η ^ (2:ℕ) = C.compactDeterminant p ^ t)
    (Z : AlgebraicGroupLieAlgebra ℂ (A₁)) :
    C.determinantTrace ((t:ℂ)/2) (P.inclusion Z) = tangentFunctional (A₁) Z (η : A₁) := by
  let ρ := P.compactRationalAction (characterType η).action
  have hρ (Y : P.k) (v : Fin 1 → ℂ) :
      ρ Y v = tangentFunctional (A₁) (P.compactTangentEquiv Y) (η : A₁) • v := by
    change LinearMap.tensorComponent (tangentFunctional (A₁) (P.compactTangentEquiv Y))
      ((characterType η).action.coact v) = _
    rw [characterType_coact,LinearMap.tensorComponent_tmul]
  have hd (H : D.h) (v : Fin 1 → ℂ) :
      ρ H.val v = ((t:ℂ)/2 * ∑ i, C.coords H i) • v := by
    let U := P.compactTangentEquiv H.val
    have he := congrArg (fun a ↦ (ClassicalFPP.SectionSix.groupLikeTangentHom U a).toAdd) h
    simp only [map_pow,map_zpow,toAdd_pow,toAdd_zpow] at he
    change (2:ℕ) • tangentFunctional (A₁) U (η : A₁) =
      t • tangentFunctional (A₁) U (C.compactDeterminant p : A₁) at he
    unfold U at he
    rw [two_smul,zsmul_eq_mul,C.compactDeterminant_diagonal] at he
    rw [hρ]
    congr 1
    linear_combination (1/2:ℂ) * he
  let Y := P.compactTangentEquiv.symm Z
  have hY := P.compactTangentEquiv_inclusion Y
  have hy : P.compactTangentEquiv Y = Z := LieEquiv.apply_symm_apply _ _
  rw [hy] at hY
  have hv := C.determinant_action ((t:ℂ)/2) ρ hd Y 1
  rw [hρ,hy,← hY] at hv
  exact (smul_left_injective ℂ (show (1 : Fin 1 → ℂ) ≠ 0 from one_ne_zero) hv).symm

end StarCoordinates

end ClassicalFPP.SectionEight
