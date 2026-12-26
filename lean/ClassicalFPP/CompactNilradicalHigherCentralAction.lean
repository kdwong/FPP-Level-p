import ClassicalFPP.CompactNilradicalCentralProjection
import ClassicalFPP.NilradicalHigherCentralAction

noncomputable section

open CategoryTheory ClassicalFPP.LieCochain Langlands.RealCoveringGroups LieAlgebra
open scoped TensorProduct

set_option quotPrecheck false

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "K" => P.k
local notation "L" => Q.l.comap P.k.incl
local notation "N" => Q.u.comap P.k.incl
local notation "U" => UniversalEnvelopingAlgebra ℂ K
local notation "Z" => Subalgebra.center ℂ U

private theorem compactLevi_lie_mem_radical (x : L) (y : N) :
    ⁅(x : K), (y : K)⁆ ∈ N := by
  let X := LieSubalgebra.inclusion Q.levi_le_parabolic (compactIntersectionIncl (P := P) Q.l x)
  let Y := compactIntersectionIncl (P := P) Q.u y
  have h := (Q.radicalAction X Y).property
  rw [Q.radical_lie] at h
  exact h

/-- The adjoint action of the compact Levi on the compact nilradical. -/
def compactLeviAdjointOnNilradical : L →ₗ⁅ℂ⁆ Module.End ℂ N where
  toFun x := (LieAlgebra.ad ℂ K (x : K)).restrict
    (fun _ hy ↦ Q.compactLevi_lie_mem_radical x ⟨_, hy⟩)
  map_add' x y := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    exact add_lie (x : K) (y : K) (v : K)
  map_smul' a x := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    exact smul_lie a (x : K) (v : K)
  map_lie' {x y} := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change ⁅⁅(x : K), (y : K)⁆, (v : K)⁆ =
      ⁅(x : K), ⁅(y : K), (v : K)⁆⁆ - ⁅(y : K), ⁅(x : K), (v : K)⁆⁆
    exact eq_sub_of_add_eq (leibniz_lie (x : K) (y : K) (v : K)).symm

theorem compactLeviAdjointOnNilradical_coe (x : L) (y : N) :
    (Q.compactLeviAdjointOnNilradical x y : K) = ⁅(x : K), (y : K)⁆ := rfl

/-- On the cohomology of the induced resolution of the compact
nilradical, an enveloping central element of the compact Lie algebra
acts by the projected compact Levi element in every degree. -/
theorem compactNilradicalProjectedCentral_homologyMap (z : Z)
    (V : ModuleCat.{u} U) (n : ℕ) :
    HomologicalComplex.homologyMap
      (linearYonedaObjPrecomp (R := ℂ)
        (inducedNormalizerChainEnd (N) (L).incl Q.compactLeviAdjointOnNilradical
          Q.compactLeviAdjointOnNilradical_coe
          (envelopingAntipode (Q.compactInvariantCentralProjection z).val)) V) n =
    HomologicalComplex.homologyMap
      (linearYonedaObjPostcomp (R := ℂ) (inducedEnvelopingComplex (N)) (centralModuleEnd z V)) n :=
  inducedNormalizer_homologyMap_eq_central (N) (L).incl Q.compactLeviAdjointOnNilradical
    Q.compactLeviAdjointOnNilradical_coe z (Q.compactInvariantCentralProjection z).val
    (Q.sub_compactInvariantCentralProjection_mem z) V n

end ClassicalFPP.ProperThetaStableParabolic
