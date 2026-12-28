import ClassicalFPP.CompactNilradicalLeviCohomology
import ClassicalFPP.PairCohomologyMaps
import ClassicalFPP.RationalCochainCoefficientChange
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

noncomputable section

open CategoryTheory LieAlgebra ClassicalFPP.Representations ClassicalFPP.LieCochain
open ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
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
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)

local notation "N" => Q.u.comap P.k.incl
local notation "H" => Q.compactLeviTangent hC
local notation "W" => Q.compactNilradicalLeviModule hC hB
local notation "b" => (LieAlgebra.ad ℂ N).toLinearMap
local notation "Res" => restrictLieFunctor (H).incl (Q.compactLeviTangentPair_inclusion hC hB)
  (Q.compactLeviTangentPair_adjoint hC hB)
local notation "J" => Q.compactNilradicalComplexAtLevi hC hB
local notation "E" => Q.compactNilradicalCochainEval hC hB
local notation "Ext" => exteriorPowerModule hB (W)

private local instance : FiniteDimensional ℂ (W).V :=
  inferInstanceAs (FiniteDimensional ℂ N)

private local instance (n : ℕ) : FiniteDimensional ℂ ((Ext) n).V :=
  Module.Finite.of_basis ((Module.finBasis ℂ (W).V).exteriorPower n)

variable {Y Y' : Representations.{u} (Q.compactLieAtLeviGroup hC)}

/-- The morphism of cochain terms obtained by postcomposing on the compact
nilradical coefficient. -/
def compactNilradicalCochainMap (f : Y ⟶ Y') (n : ℕ) :
    ((J) Y).term n ⟶ ((J) Y').term n :=
  (tensorRight (finiteDualModule hB ((Ext) n)) hB).map ((Res).map f)

set_option maxHeartbeats 900000 in
theorem compactNilradicalCochainMap_eval (f : Y ⟶ Y') (n : ℕ)
    (z : (((J) Y).term n).V) (x : Fin n → N) :
    (E) Y' n (linearMap (Q.compactNilradicalCochainMap hC hB f n) z) x =
      linearMap f ((E) Y n z x) := by
  have he (Z : Representations.{u} (Q.compactLieAtLeviGroup hC))
      (w : (((J) Z).term n).V) :
      (E) Z n w x = tensorDualEval hB ((Ext) n) ((Res).obj Z) w
        (exteriorPower.ιMulti ℂ n x) := by
    change exteriorPower.alternatingMapLinearEquiv.symm
      (tensorDualEval hB ((Ext) n) ((Res).obj Z) w) x = _
    rw [exteriorPower.alternatingMapLinearEquiv_symm_apply, LinearMap.compAlternatingMap_apply]
    rfl
  rw [he, he]
  exact tensorDualEval_map hB ((Ext) n) ((Res).map f) z (exteriorPower.ιMulti ℂ n x)

theorem compactNilradicalCochainMap_d (f : Y ⟶ Y') (n : ℕ)
    (z : (((J) Y).term n).V) :
    ((J) Y').d n (linearMap (Q.compactNilradicalCochainMap hC hB f n) z) =
      linearMap (Q.compactNilradicalCochainMap hC hB f (n + 1)) (((J) Y).d n z) := by
  let ρ (Z : Representations.{u} (Q.compactLieAtLeviGroup hC)) :=
    (Z.action.comp (N).incl).toLinearMap
  have hmap (k : ℕ) (w : (((J) Y).term k).V) :
      (E) Y' k (linearMap (Q.compactNilradicalCochainMap hC hB f k) w) =
        (linearMap f).compAlternatingMap ((E) Y k w) :=
    AlternatingMap.ext fun x ↦ Q.compactNilradicalCochainMap_eval hC hB f k w x
  apply ((E) Y' (n + 1)).injective
  rw [Q.compactNilradicalCochainEval_d, hmap, hmap, Q.compactNilradicalCochainEval_d]
  exact (differential_postcompose (ρ Y) (ρ Y') (b)
    (fun x y ↦ (lie_skew y x).symm) (linearMap f)
    (fun x v ↦ (morphism_intertwines f).1 ((N).incl x) v) n ((E) Y n z)).symm

/-- The induced map on compact nilradical cohomology. -/
def compactNilradicalCohomologyMap (f : Y ⟶ Y') (n : ℕ) :
    ((J) Y).cohomology n ⟶ ((J) Y').cohomology n :=
  Cochain.mapCohomology (Q.compactNilradicalCochainMap hC hB f)
    (Q.compactNilradicalCochainMap_d hC hB f) n

local notation "Hmap" => Q.compactNilradicalCohomologyMap hC hB

/-- A decomposition of the coefficient identity is also a decomposition
of the identity on compact nilradical cohomology. -/
theorem compactNilradicalCohomology_decomposition
    {L R : Representations.{u} (Q.compactLieAtLeviGroup hC)}
    (i : L ⟶ Y) (p : Y ⟶ L) (q : Y ⟶ R) (s : R ⟶ Y)
    (h : ∀ x : Y.V, linearMap i (linearMap p x) + linearMap s (linearMap q x) = x)
    (n : ℕ) (x : (((J) Y).cohomology n).V) :
    linearMap (Hmap i n) (linearMap (Hmap p n) x) +
      linearMap (Hmap s n) (linearMap (Hmap q n) x) = x := by
  letI := (((J) Y).cycles n).asGK.coaction
  let B₀ := ((J) Y).boundariesInCycles n
  let cycleMap {U V : Representations.{u} (Q.compactLieAtLeviGroup hC)} (f : U ⟶ V) :=
    Cochain.mapCycles («J» := (J) U) (J' := (J) V) (Q.compactNilradicalCochainMap hC hB f)
      (Q.compactNilradicalCochainMap_d hC hB f) n
  obtain ⟨z, rfl⟩ := B₀.carrier.toSubmodule.mkQ_surjective x
  change B₀.projection (linearMap (cycleMap i) (linearMap (cycleMap p) z)) +
    B₀.projection (linearMap (cycleMap s) (linearMap (cycleMap q) z)) = B₀.projection z
  rw [← map_add]
  apply congrArg B₀.projection
  apply Subtype.ext
  let coefficientMap {U V : Representations.{u} (Q.compactLieAtLeviGroup hC)} (f : U ⟶ V) :=
    linearMap (Q.compactNilradicalCochainMap hC hB f n)
  let z₀ : (((J) Y).term n).V := z.val
  change coefficientMap i (coefficientMap p z₀) + coefficientMap s (coefficientMap q z₀) = z₀
  apply ((E) Y n).injective
  apply AlternatingMap.ext
  intro t
  simp only [map_add, AlternatingMap.add_apply, coefficientMap,
    compactNilradicalCochainMap_eval]
  exact h _

/-- Finite-dimensional coefficients give finite-dimensional compact
nilradical cohomology in every degree. -/
theorem finite_compactNilradicalCohomology_of_finite_coefficient (Y : Representations.{u}
    (Q.compactLieAtLeviGroup hC)) [Module.Finite ℂ Y.V] (n : ℕ) :
    Module.Finite ℂ (((J) Y).cohomology n).V := by
  letI : Module.Finite ℂ (((J) Y).term n).V :=
    inferInstanceAs (Module.Finite ℂ (Y.V ⊗[ℂ] Module.Dual ℂ ((Ext) n).V))
  exact (((J) Y)).finite_cohomology_of_finite_term n

end ClassicalFPP.ProperThetaStableParabolic
