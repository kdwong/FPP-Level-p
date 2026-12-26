import ClassicalFPP.InducedEnvelopingCentralComparison
import ClassicalFPP.InducedEnvelopingNormalizerLift
import ClassicalFPP.NilradicalInvariantCentralAction

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.LieCochain
open scoped TensorProduct

namespace ClassicalFPP.LieCochain

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ

/-- A normalizing enveloping element acts on induced cohomology as a
central element if their difference belongs to the left ideal generated
by the subalgebra. The action on cochains is by precomposition with
the antipode of the normalizing element. -/
theorem inducedNormalizer_homologyMap_eq_central
    {g l : Type u} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [LieRing l] [LieAlgebra ℂ l] (N : LieSubalgebra ℂ g) (j : l →ₗ⁅ℂ⁆ g)
    (β : l →ₗ⁅ℂ⁆ Module.End ℂ N) (hβ : ∀ (x : l) (y : N), (β x y : g) = ⁅j x, (y : g)⁆)
    (z : Subalgebra.center ℂ (U g)) (a : U l)
    (ha : z.val - inc j a ∈
      Submodule.span ℂ {v : U g | ∃ (x : N) (w : U g), v = w * ι (x : g)})
    (V : ModuleCat.{u} (U g)) (n : ℕ) :
    HomologicalComplex.homologyMap
      (linearYonedaObjPrecomp (R := ℂ)
        (inducedNormalizerChainEnd N j β hβ (envelopingAntipode a)) V) n =
    HomologicalComplex.homologyMap
      (linearYonedaObjPostcomp (R := ℂ) (inducedEnvelopingComplex N) (centralModuleEnd z V)) n := by
  refine inducedEnveloping_homologyMap_eq_central N z (inc j a)
    (inducedNormalizerChainEnd N j β hβ (envelopingAntipode a)) (fun v ↦ ?_) ha V n
  let w : inducedEnvelopingChains N 0 := v
  change inducedEnvelopingDegreeZero N
      (inducedEnvelopingNormalizerLift N j β 0 (envelopingAntipode a) w) =
    inducedEnvelopingDegreeZero N w * inc j a
  rw [inducedEnvelopingNormalizerLift_degreeZero, envelopingAntipode_involutive]

end ClassicalFPP.LieCochain

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "U" => UniversalEnvelopingAlgebra ℂ 𝔤

private abbrev leviAdjointOnNilradical : Q.l →ₗ⁅ℂ⁆ Module.End ℂ Q.u :=
  Q.radicalAction.comp (LieSubalgebra.inclusion Q.levi_le_parabolic)

private theorem leviAdjointOnNilradical_coe (x : Q.l) (y : Q.u) :
    (leviAdjointOnNilradical Q x y : 𝔤) = ⁅(x : 𝔤), (y : 𝔤)⁆ :=
  Q.radical_lie (LieSubalgebra.inclusion Q.levi_le_parabolic x) y

/-- Precomposition by this chain endomorphism induces the action of the
projected Levi central element on the contravariant Hom complex. -/
def nilradicalProjectedCentralChainEnd (z : Subalgebra.center ℂ U) :
    inducedEnvelopingComplex Q.u ⟶ inducedEnvelopingComplex Q.u :=
  inducedNormalizerChainEnd Q.u Q.l.incl (leviAdjointOnNilradical Q)
    (leviAdjointOnNilradical_coe Q)
    (envelopingAntipode (Q.invariantCentralProjection z).val)

/-- The projected central action and the ambient coefficient action agree
in every degree on the cohomology computed by the induced exterior resolution. -/
theorem nilradicalProjectedCentralChainEnd_homologyMap (z : Subalgebra.center ℂ U)
    (V : ModuleCat.{u} U) (n : ℕ) :
    HomologicalComplex.homologyMap
      (linearYonedaObjPrecomp (R := ℂ) (Q.nilradicalProjectedCentralChainEnd z) V) n =
    HomologicalComplex.homologyMap
      (linearYonedaObjPostcomp (R := ℂ) (inducedEnvelopingComplex Q.u) (centralModuleEnd z V)) n :=
  inducedNormalizer_homologyMap_eq_central Q.u Q.l.incl (leviAdjointOnNilradical Q)
    (leviAdjointOnNilradical_coe Q) z (Q.invariantCentralProjection z).val
    (Q.sub_invariantCentralProjection_mem z) V n

end ClassicalFPP.ProperThetaStableParabolic
