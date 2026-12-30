import AlgebraicFPP.NestedRadical
import ClassicalFPP.SectionFourNestedRelativeCartanProjection
import ClassicalFPP.ParabolicRhoTrace
import ClassicalFPP.ParabolicRhoShift

/-! Normalization of relative induction for two nested parabolics
with common positive Cartan. The equality of characters is expressed
on the entire Cartan, including its split directions. -/

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour.NestedNormalizedParabolicData

universe u


variable {A₀ B₁ B₂ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B₁] [HopfAlgebra ℂ B₁] [CommRing B₂] [HopfAlgebra ℂ B₂]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {Q₁ : ProperThetaStableParabolic P B₁}
  [Q₁.ambientPair.Presentation] {Q₂ : ProperThetaStableParabolic P B₂}
  [Q₂.ambientPair.Presentation] (N : NestedNormalizedParabolicData Q₁ Q₂)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "R" => N.relative

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "E" => nestedRelativeCartanEquiv N

/-- Identification of the dual Cartans of both stages. -/
def transportWeight (lam : Module.Dual ℂ Q₁.C.h) : Module.Dual ℂ Q₂.C.h :=
  lam.comp (E).symm.toLieHom.toLinearMap

@[simp] theorem transportWeight_apply (lam : Module.Dual ℂ Q₁.C.h) (x : Q₁.C.h) :
    N.transportWeight lam ((E) x) = lam x :=
  congrArg lam ((E).symm_apply_apply x)

/-- The character used for the determinant twist at the relative stage. -/
def determinantWeight : Module.Dual ℂ Q₁.C.h :=
  ((R).determinant.differential.comp N.relativeLeviInParabolic).toLinearMap.comp
    (LieSubalgebra.inclusion Q₁.cartan_le_levi).toLinearMap

omit [IsSemisimple ℝ g₀] in
private theorem rho_common (C D : PositiveCartan 𝔤) (h : C = D) (x : C.h) :
    C.rho x = D.rho (LieEquiv.ofEq _ _
      (congrArg (fun T : PositiveCartan 𝔤 ↦ (T.h : Set 𝔤)) h) x) := by
  subst D
  rfl

private theorem determinantTrace_cartan (x : Q₁.C.h) :
    Q₁.determinantTrace (LieSubalgebra.inclusion Q₁.cartan_le_levi x) = 2 * Q₁.rhoU x := by
  rw [← Q₁.leviRhoUCharacter_restrict]
  change _ = 2 * ((1 / 2 : ℂ) * Q₁.determinantTrace (LieSubalgebra.inclusion Q₁.cartan_le_levi x))
  rw [← mul_assoc,show (2 : ℂ) * (1 / 2) = 1 by norm_num,one_mul]

theorem determinantWeight_apply (x : Q₁.C.h) :
    N.determinantWeight x = 2 * (Q₁.rhoU x - Q₂.rhoU ((E) x)) := by
  have ht := N.determinantTrace_stages N.radical_inclusion N.radical_decomposition
    (LieSubalgebra.inclusion Q₁.cartan_le_levi x)
  change Q₁.determinantTrace (LieSubalgebra.inclusion Q₁.cartan_le_levi x) =
    Q₂.determinantTrace (LieSubalgebra.inclusion Q₂.cartan_le_levi ((E) x)) +
      N.determinantWeight x at ht
  rw [determinantTrace_cartan, determinantTrace_cartan] at ht
  linear_combination -ht

/-- The normalized character of the relative induction at parameter
$\lambda$ is $\lambda+\rho(\mathfrak u_1)-\rho(\mathfrak u_2)$. -/
theorem normalizedWeight (lam : Module.Dual ℂ Q₁.C.h) :
    N.transportWeight (lam + N.determinantWeight + Q₁.rhoL) =
      (N.transportWeight (lam + Q₁.rhoU) - Q₂.rhoU) + Q₂.rhoL := by
  ext y
  let x := (E).symm y
  have he : y = (E) x := ((E).apply_symm_apply y).symm
  rw [he]
  have hρ : Q₁.C.rho x = Q₂.C.rho ((E) x) := rho_common Q₁.C Q₂.C N.commonCartan x
  rw [Q₁.rho_eq_rhoL_add_rhoU,Q₂.rho_eq_rhoL_add_rhoU,
    LinearMap.add_apply, LinearMap.add_apply] at hρ
  simp only [LinearMap.add_apply, LinearMap.sub_apply, transportWeight_apply, determinantWeight_apply]
  linear_combination hρ

end ClassicalFPP.SectionFour.NestedNormalizedParabolicData
