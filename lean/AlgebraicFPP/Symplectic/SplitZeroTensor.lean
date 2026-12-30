import ClassicalFPP.SectionFourZeroGradeTransport

/-! Tensor restriction before and after putting the zero grading in
its canonical symplectic coordinates. -/
noncomputable section
open Langlands.HarishChandra

open LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

namespace Retained

/-- Equivariance of a tensor map when the first summand of a Levi acts
on the first tensor factor. -/
def tensorOnFirst {H g : Type} [LieRing H] [LieAlgebra ℂ H] [LieRing g] [LieAlgebra ℂ g]
    (V : ModuleCat.{0} ℂ) (a : H →ₗ⁅ℂ⁆ Module.End ℂ V)
    (Y : ModuleCat.{0} ℂ) (b : g →ₗ⁅ℂ⁆ Module.End ℂ Y)
    (U : ModuleCat.{0} ℂ) (σ : H → g) : Prop :=
  ∃ T : V ⊗[ℂ] U →ₗ[ℂ] Y, Function.Bijective T ∧
    ∀ x v w, T (a x v ⊗ₜ[ℂ] w) = b (σ x) (T (v ⊗ₜ[ℂ] w))

private theorem tensorOnFirst.congr {H g : Type} [LieRing H] [LieAlgebra ℂ H]
    [LieRing g] [LieAlgebra ℂ g] {V Y U : ModuleCat.{0} ℂ}
    {a a' : H →ₗ⁅ℂ⁆ Module.End ℂ V} {b : g →ₗ⁅ℂ⁆ Module.End ℂ Y}
    {σ : H → g} (ha : a = a') (h : tensorOnFirst V a' Y b U σ) :
    tensorOnFirst V a Y b U σ := ha.symm ▸ h

section Coordinates

variable {A B g₁ g₂ : Type} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g₁] [LieAlgebra ℂ g₁]
  [LieRing g₂] [LieAlgebra ℂ g₂] (U : GKCoordinates A g₁) [U.Presentation]
  (W : GKCoordinates B g₂) [R : W.Presentation]
  (φ : A →ₐc[ℂ] B) (j : g₂ →ₗ⁅ℂ⁆ g₁)
  (hi : ∀ D : AlgebraicGroupLieAlgebra ℂ B,
    j (W.inclusion D) = U.inclusion (coordinateTangentMap φ D))
  (ha : ∀ (k : B →ₐ[ℂ] ℂ) (z : g₂),
    j (atPoint k W.adjoint z) = atPoint (k.comp φ.toAlgHom) U.adjoint (j z))
  (hp : AlgebraicPointsSeparate B) (Z : Representations.{0} U)

local notation "T" => pairCoordinateTransport U W φ j hi ha hp Z
variable (ht : (pairCoordinateTransport U W φ j hi ha hp Z).IsHarishChandra)
variable {g : Type} [LieRing g] [LieAlgebra ℂ g]
    (Y : ModuleCat.{0} ℂ) (b : g →ₗ⁅ℂ⁆ Module.End ℂ Y)
    (V : ModuleCat.{0} ℂ) (σ : g₂ → g)

abbrev TransportedTensor : Prop :=
  let X : HC.{0} R.pair := ⟨(T), (T).isHC_iff.mpr ht⟩
  tensorOnFirst X.obj.V X.obj.lieAction Y b V σ

theorem tensor_of_coordinates
    (h : tensorOnFirst Z.V (Z.action.comp j) Y b V σ) :
    TransportedTensor U W φ j hi ha hp Z ht Y b V σ :=
  tensorOnFirst.congr (V := Z.V) (pairCoordinateTransport_action U W φ j hi ha hp Z) h

end Coordinates

abbrev ZeroTensor {r : ℕ} {B g : Type} [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates B g} [P.Presentation]
    (X : HC.{0} (splitSymplecticPresentation r).pair)
    (Z : Representations.{0} P) (U : ModuleCat.{0} ℂ)
    (σ : (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) → g) : Prop :=
  tensorOnFirst X.obj.V X.obj.lieAction Z.V Z.action U σ

variable {B g : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation] {r : ℕ}
  (f : Fin r → ℝ) (hf : f = 0)
  (W : Representations.{0} (originalGradedLeviPair r f)) (hw : W.IsHarishChandra)
  (Z : Representations.{0} P) (U : ModuleCat.{0} ℂ)
  (σ : (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) → g)

abbrev onZeroGrade : Prop :=
  tensorOnFirst W.V (W.action.comp (zeroGradeLieEquiv f hf).toLieHom) Z.V Z.action U σ

theorem zero_of_grade (h : onZeroGrade f hf W Z U σ) :
    ZeroTensor (zeroGradeObject f hf W hw) Z U σ :=
  tensor_of_coordinates (originalGradedLeviPair r f) (originalSymplecticCartanPair r).pairCoordinates
    (zeroGradeCoordinateEquiv f hf).toBialgHom (zeroGradeLieEquiv f hf).toLieHom
    (zeroGradePair_inclusion f hf) (zeroGradePair_adjoint f hf)
    (compactCoordinateAlgebraicPointsSeparate r) W (zeroGradeModule_harishChandra f hf W hw)
    Z.V Z.action U σ h

end Retained
end ClassicalFPP.SectionFour
