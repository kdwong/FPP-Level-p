import ClassicalFPP.LeviNilradicalCohomology
import ClassicalFPP.PairNilradicalCohomologyCentralAction

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.LieCochain
open scoped TensorProduct

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hB : RationalComodule.AlgebraicPointsSeparate B) (X : Representations.{u} Q.ambientPair)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "J" => Q.nilradicalComplexAtLevi hB X
local notation "QEval" => Q.nilradicalCochainEval hB X
local notation "β" => (Q.radicalLeviModule hB).action

local instance ambientEnvelopingModule : Module (U 𝔤) X.V := X.envelopingModule

local instance ambientEnvelopingTower : IsScalarTower ℂ (U 𝔤) X.V :=
  IsScalarTower.of_algebraMap_smul (by
    intro c v
    change (UniversalEnvelopingAlgebra.lift ℂ X.action) (algebraMap ℂ (U 𝔤) c) v = c • v
    rw [(UniversalEnvelopingAlgebra.lift ℂ X.action).commutes]
    rfl)

local notation "XU" => ModuleCat.of (U 𝔤) X.V

private theorem ambientEnveloping_ι_smul (x : 𝔤) (v : X.V) :
    ι x • v = X.action x v := by
  change (UniversalEnvelopingAlgebra.lift ℂ X.action) (ι x) v = _
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]

theorem nilradicalCochainEval_action (n : ℕ) (x : Q.l) (v : ((J).term n).V) :
    QEval n (((J).term n).action x v) = cochainAction (X.action (Q.l.incl x)) (β x) n (QEval n v) := by
  let : FiniteDimensional ℂ (Q.radicalLeviModule hB).V :=
    inferInstanceAs (FiniteDimensional ℂ Q.u)
  exact cochainPairEval_action hB (Q.radicalLeviModule hB) (Q.leviRestriction X) n x v

private theorem nilradicalCochainEval_enveloping_d (n : ℕ) (v : ((J).term n).V) :
    QEval (n + 1) ((J).d n v) =
      differential (inducedEnvelopingCoefficientAction (V := X.V) Q.u)
        (LieAlgebra.ad ℂ Q.u).toLinearMap n (QEval n v) := by
  have hr :
      inducedEnvelopingCoefficientAction (V := X.V) Q.u = (X.action.comp Q.u.incl).toLinearMap := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro w
    exact Q.ambientEnveloping_ι_smul X (Q.u.incl x) w
  rw [hr]
  exact Q.nilradicalCochainEval_d hB X n v

/-- Evaluation identifies the cochain complex obtained from the induced
enveloping resolution with the underlying nilradical cochains of the Levi pair. -/
def nilradicalEnvelopingCochainIso :
    (inducedEnvelopingComplex Q.u).linearYonedaObj ℂ XU ≅ (J).underlyingComplex :=
  inducedEnvelopingCochainComplexIso Q.u (J).underlyingComplex QEval (by
    intro n v
    have hd : ((J).underlyingComplex.d n (n + 1)).hom = (J).d n := by
      change (Representations.forgetLinear.map ((J).toCategorical.d n (n + 1))).hom = (J).d n
      rw [Representations.Cochain.toCategorical_d]
      rfl
    change QEval (n + 1) (((J).underlyingComplex.d n (n + 1)).hom v) = _
    rw [hd]
    exact Q.nilradicalCochainEval_enveloping_d hB X n v)

/-- If an ambient central element acts by a scalar on the coefficient
module, its projected Levi element acts by that scalar on the actual
Levi joint module of nilradical cohomology, in every degree. -/
theorem nilradicalComplexAtLevi_projectedCentral_smul (z : Subalgebra.center ℂ (U 𝔤))
    (c : ℂ) (hz : ∀ v : X.V, (UniversalEnvelopingAlgebra.lift ℂ X.action) z.val v = c • v)
    (n : ℕ) (v : ((J).cohomology n).V) :
    (UniversalEnvelopingAlgebra.lift ℂ ((J).cohomology n).action) (Q.invariantCentralProjection z).val v =
      c • v := by
  have hβ (x : Q.l) (y : Q.u) : ((show Q.u from β x y) : 𝔤) = ⁅Q.l.incl x, (y : 𝔤)⁆ :=
    Q.radical_lie (LieSubalgebra.inclusion Q.levi_le_parabolic x) y
  refine pairCohomology_normalizer_eq_scalar Q.u Q.l.incl β (J) QEval hβ
    (Q.nilradicalCochainEval_enveloping_d hB X) ?_ z _ (Q.sub_invariantCentralProjection_mem z) c hz n v
  intro m x w
  have he : Algebra.lsmul ℂ ℂ X.V (ι (Q.l.incl x)) = X.action (Q.l.incl x) :=
    LinearMap.ext (Q.ambientEnveloping_ι_smul X (Q.l.incl x))
  rw [he]
  exact Q.nilradicalCochainEval_action hB X m x w

/-- The same comparison on the nilradical cohomology of the original
ambient algebraic joint module. -/
theorem nilradicalCohomology_projectedCentral_smul (M : Representations.{u} P.pairCoordinates)
    (z : Subalgebra.center ℂ (U 𝔤)) (c : ℂ)
    (hz : ∀ v : M.V, (UniversalEnvelopingAlgebra.lift ℂ M.action) z.val v = c • v)
    (n : ℕ) (v : (Q.nilradicalCohomology hB M n).V) :
    (UniversalEnvelopingAlgebra.lift ℂ (Q.nilradicalCohomology hB M n).action)
        (Q.invariantCentralProjection z).val v = c • v :=
  Q.nilradicalComplexAtLevi_projectedCentral_smul hB
    (Representations.restrictCompact Q.compactPairRestriction M) z c hz n v

end ClassicalFPP.ProperThetaStableParabolic
