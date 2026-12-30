import AlgebraicFPP.HCHermitianCriterion
import ClassicalFPP.PairCategory
import ClassicalFPP.CartanPairConnectedIntertwiners
import ClassicalFPP.ComplexifiedFixedAlgebra

/-! Inner Cartan involutions on the original algebraic pair. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open ClassicalFPP.Representations ClassicalFPP.RationalComodule WithConv
open scoped TensorProduct

namespace ClassicalFPP.ABPTV

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

universe u

variable {A₀ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P : CartanPair A₀ g₀} [R : P.pairCoordinates.Presentation]
  (X : HC.{u} R.pair)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "V" => inCoordinates (P := P.pairCoordinates) R X


private def compactActionIso (k : R.K) : X.obj.V ≃ₗ[ℂ] X.obj.V where
  toLinearMap := X.obj.compactAction k
  invFun := X.obj.compactAction k⁻¹
  left_inv v := by
    change X.obj.compactAction k⁻¹ (X.obj.compactAction k v) = v
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  right_inv v := by
    change X.obj.compactAction k (X.obj.compactAction k⁻¹ v) = v
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl

/-- An implementing compact element gives the required twist if its
action on the given module commutes with the compact action. -/
theorem cartanTwist_of_inner_commuting (k : R.K)
    (hk : ∀ z, R.pair.adjoint k z = complexificationLieEquiv P.theta z)
    (hc : ∀ t v, X.obj.compactAction k (X.obj.compactAction t v) =
      X.obj.compactAction t (X.obj.compactAction k v)) :
    IsIsomorphicToCartanTwist (P := P) R X := by
  refine ⟨compactActionIso (P := P) X k,
    ((Representations.colinear_iff (V) (V) (X.obj.compactAction k)).mpr hc).symm, ?_⟩
  intro z v
  change X.obj.compactAction k (X.obj.lieAction (1 ⊗ₜ[ℝ] z) v) =
    X.obj.lieAction (1 ⊗ₜ[ℝ] P.theta z) (X.obj.compactAction k v)
  rw [X.obj.isGK.2.1, hk, complexificationLieEquiv_tmul]

/-- A central implementing element suffices even if the compact group
is disconnected. -/
theorem cartanTwist_of_inner_central (k : R.K)
    (hk : ∀ z, R.pair.adjoint k z = complexificationLieEquiv P.theta z)
    (hc : ∀ t, k * t = t * k) : IsIsomorphicToCartanTwist (P := P) R X := by
  apply cartanTwist_of_inner_commuting X k hk
  intro t v
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, hc]

/-- For a connected compact group the required commutation follows
from the equality of the compact Lie algebra with the fixed algebra
of the Cartan involution. -/
theorem cartanTwist_of_inner_connected (k : R.K)
    (hk : ∀ z, R.pair.adjoint k z = complexificationLieEquiv P.theta z)
    (hc : ∀ a : A, a * a = a → a = 0 ∨ a = 1) :
    IsIsomorphicToCartanTwist (P := P) R X := by
  apply cartanTwist_of_inner_commuting X k hk
  apply (Representations.colinear_iff (V) (V) (X.obj.compactAction k)).mp
  letI := (V).coaction
  apply P.colinear_of_compactTangentIntertwining R.separates hc (X.obj.compactAction k)
  intro D v
  have hm : P.inclusion D ∈ complexifiedLieSubalgebra (fixedLieSubalgebra P.theta) := by
    rw [← P.range_eq_fixed]
    exact ⟨D, rfl⟩
  have ht := (SectionFour.complexified_fixed_iff P.theta P.isCartan.1 _).mp hm
  have hd : X.obj.lieAction (P.inclusion D) =
      TauCeti.Comodule.coactComponent (tangentFunctional (A) D) := (V).differential D
  rw [RationalComodule.lieAction_apply, RationalComodule.lieAction_apply, ← hd,
    X.obj.isGK.2.1, hk, ht]

/-- The final assertion of Theorem 2.4 under the criterion of Davis and
Mason-Brown, for a connected compact group. -/
theorem hermitian_of_inner_cartan (h24 : HermitianCriterionStatement.{u,u,u} P)
    (k : R.K) (hk : ∀ z, R.pair.adjoint k z = complexificationLieEquiv P.theta z)
    (hc : ∀ a : A, a * a = a → a = 0 ∨ a = 1)
    (C : PositiveCartan (ℂ ⊗[ℝ] g₀)) (hs : Simple X)
    (hχ : C.HasRealInfinitesimalCharacter X.obj.lieAction) :
    IsHermitian (P := P) R X :=
  (h24 X C hs hχ).mp (cartanTwist_of_inner_connected X k hk hc)

end ClassicalFPP.ABPTV
