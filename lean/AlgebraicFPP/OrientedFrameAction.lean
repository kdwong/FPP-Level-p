import SharedGK.Modules.Basic
import AlgebraicFPP.OrientedSplitProjection

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped ComplexConjugate
open OrdinaryInduction LieAlgebra SectionFour
set_option quotPrecheck false
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "o" => (⟨0, Set.mem_Ici.mpr (le_refl (0 : ℝ))⟩ : Ray)
local notation "oneRay" => (⟨1, Set.mem_Ici.mpr (zero_le_one (α := ℝ))⟩ : Ray)
variable {A B g₀ l K : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [LieRing l] [LieAlgebra ℂ l] [Group K]
  {P : CartanPair A g₀} [P.pairCoordinates.Presentation] {M : GKCoordinates B l} [ρ : M.Presentation]
  (N : NormalizedData P.pairCoordinates M) (Z : Representations.{0} M)
  (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "p" => N.parabolicData.parabolic
local notation "θ" => complexificationLieEquiv P.theta
local notation "r₀" => N.parabolicData.compact.coordinate
local notation "proj₀" => N.parabolicData.projection
variable {a : Type} [AddCommGroup a] [Module ℂ a] (S : SplitData N a)

namespace IntegralDatum

variable {R : IntegralDatum} {I : Finset (Fin R.f)} (E : R.SplitCoordinates a)
  (c : R.CartanSigns I)


/-- The sign identities on the inducing characters follow from the
orthogonal action on the split axes of the original parabolic. -/
theorem frame_of_axis_action
    (D : SplitAxes N S E)
    (hi : Function.Injective D.incl)
    (hp : ∀ y, D.incl y ∈ P.p)
    (hr : ∀ y, complexificationConjugation g₀ (D.incl y) ∈ LinearMap.range D.incl)
    (k : WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)) (j : N.parabolicData.parabolic ≃ₗ⁅ℂ⁆ N.parabolicData.parabolic)
    (hj : ∀ x, atPoint k.ofConv P.adjoint ((θ) x.val) = (j x).val)
    (β : (B →ₐ[ℂ] ℂ) ≃ (B →ₐ[ℂ] ℂ))
    (hβ : ∀ q, k * WithConv.toConv (q.comp N.parabolicData.compact.coordinate.toAlgHom) =
      WithConv.toConv ((β q).comp N.parabolicData.compact.coordinate.toAlgHom) * k)
    (U : Z.V ≃ₗ[ℂ] Z.V)
    (hZ : ∀ x z, U (Z.action (N.parabolicData.projection (j x)) z) = Z.action (N.parabolicData.projection x) (U z))
    (hK : ∀ q z, U (atPoint (β q) Z.coaction z) = atPoint q Z.coaction (U z))
    (hker : ∀ x, N.parabolicData.projection (j x) = 0 ↔ N.parabolicData.projection x = 0)
    (hact : ∀ i, atPoint k.ofConv P.adjoint (D.incl (E.symm (Pi.single i 1))) =
      - (c.scalarSign i • D.incl (E.symm (Pi.single i 1)))) :
    FrameSymmetry N Z S (R.parameterAt E R.x) (R.lineDirection E I) := by
  let φ := (θ).trans (atPointLieEquiv k.ofConv P.adjoint P.preservesBracket)
  have ha (i) : φ (D.incl (E.symm (Pi.single i 1))) =
      c.scalarSign i • D.incl (E.symm (Pi.single i 1)) := by
    change atPointLieEquiv k.ofConv P.adjoint P.preservesBracket
      ((θ) (D.incl (E.symm (Pi.single i 1)))) = _
    rw [atPointLieEquiv_apply, P.complexificationTheta_neg (hp _),map_neg,hact,neg_neg]
  have he (x : N.parabolicData.parabolic) : φ x.val = (j x).val := by
    change atPointLieEquiv k.ofConv P.adjoint P.preservesBracket ((θ) x.val) = _
    rw [atPointLieEquiv_apply]
    exact hj x
  have hz (x : N.parabolicData.parabolic) :
      S.projection (j x) = c.correct E (S.projection x) :=
    D.correct_projection c hi hp hr φ ha x (j x) (he x)
  refine frame_of_orthogonal_correction N Z S E c k j hj β hβ U hZ hK hker ?_ ?_
  · intro x i
    rw [hz, CartanSigns.correct_apply]
    rfl
  intro x i
  rw [hz, CartanSigns.correct_apply]
  exact one_mul _

end IntegralDatum
end ClassicalFPP.SectionSix
