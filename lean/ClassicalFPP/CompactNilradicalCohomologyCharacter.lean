import ClassicalFPP.CompactNilradicalLeviCohomology
import ClassicalFPP.PairNilradicalCohomologyCentralAction

noncomputable section

open CategoryTheory ClassicalFPP.LieCochain ClassicalFPP.RationalComodule
open Langlands.RealCoveringGroups
open scoped TensorProduct

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (Y : Representations.{u} (Q.compactLieAtLeviGroup hC))

local notation "K" => P.k
local notation "H" => Q.compactLeviTangent hC
local notation "L" => Q.l.comap P.k.incl
local notation "N" => Q.u.comap P.k.incl
local notation "e" => Q.compactLeviTangentLieEquiv hC
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "Z" => Subalgebra.center ℂ (U K)
local notation "J" => Q.compactNilradicalComplexAtLevi hC hB Y
local notation "E" => Q.compactNilradicalCochainEval hC hB Y

local instance compactCoefficientModule : Module (U K) Y.V := Y.envelopingModule

local instance compactCoefficientTower : IsScalarTower ℂ (U K) Y.V :=
  IsScalarTower.of_algebraMap_smul (by
    intro c v
    change (UniversalEnvelopingAlgebra.lift ℂ Y.action) (algebraMap ℂ (U K) c) v = c • v
    rw [(UniversalEnvelopingAlgebra.lift ℂ Y.action).commutes]
    rfl)

private theorem compactCoefficient_ι_smul (x : K) (v : Y.V) :
    ι x • v = Y.action x v := by
  change (UniversalEnvelopingAlgebra.lift ℂ Y.action) (ι x) v = _
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]

/-- The projection of the compact centre to the enveloping algebra
of the differentiated compact Levi. -/
abbrev compactTangentCentralProjection (z : Z) : U H :=
  inc (e).symm.toLieHom (Q.compactInvariantCentralProjection z).val

set_option maxHeartbeats 900000 in
/-- A compact central element acting by a scalar on the coefficient has
the same scalar action, via its projected Levi element, on compact
nilradical cohomology in every degree. -/
theorem compactNilradicalCohomology_projectedCentral_smul (z : Z) (c : ℂ)
    (hz : ∀ v : Y.V, (UniversalEnvelopingAlgebra.lift ℂ Y.action) z.val v = c • v)
    (n : ℕ) (v : ((J).cohomology n).V) :
    (UniversalEnvelopingAlgebra.lift ℂ ((J).cohomology n).action)
      (Q.compactTangentCentralProjection hC z) v = c • v := by
  let β := Q.compactLeviAdjointOnNilradical.comp (e).toLieHom
  have hj : (H).incl.comp (e).symm.toLieHom = (L).incl := LieHom.ext fun _ ↦ rfl
  have ha : inc (H).incl (Q.compactTangentCentralProjection hC z) =
      inc (L).incl (Q.compactInvariantCentralProjection z).val := by
    change ((inc (H).incl).comp (inc (e).symm.toLieHom)) (Q.compactInvariantCentralProjection z).val = _
    rw [← TauCeti.UniversalEnvelopingAlgebra.map_comp, hj]
  have hβ (x : H) (y : N) : (β x y : K) = ⁅(H).incl x, (y : K)⁆ :=
    Q.compactLeviAdjointOnNilradical_coe (e x) y
  refine pairCohomology_normalizer_eq_scalar (N) (H).incl β (J) (E) hβ ?_ ?_ z _ ?_ c hz n v
  · intro m w
    have hr : inducedEnvelopingCoefficientAction (V := Y.V) (N) =
        (Y.action.comp (N).incl).toLinearMap :=
      LinearMap.ext fun y ↦ LinearMap.ext (Q.compactCoefficient_ι_smul hC Y ((N).incl y))
    rw [hr]
    exact Q.compactNilradicalCochainEval_d hC hB Y m w
  · intro m x w
    have hr : Algebra.lsmul ℂ ℂ Y.V (ι ((H).incl x)) = Y.action ((H).incl x) :=
      LinearMap.ext (Q.compactCoefficient_ι_smul hC Y ((H).incl x))
    rw [hr]
    exact Q.compactNilradicalCochainEval_action hC hB Y m x w
  · rw [ha]
    exact Q.sub_compactInvariantCentralProjection_mem z

end ClassicalFPP.ProperThetaStableParabolic
