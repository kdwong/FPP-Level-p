import ClassicalFPP.CompactParabolicComodules
import ClassicalFPP.PairTensorCochainCoefficientMap
import ClassicalFPP.FiniteRationalCochainCoefficients
import ClassicalFPP.CompactFiniteHom
import ClassicalFPP.CartanCompactLiePairs
import ClassicalFPP.ComoduleFactorization

noncomputable section

open CategoryTheory ClassicalFPP.LieCochain ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (X : Representations.{u} (P.compactLiePair hC))
  {U : Type v} {S : Type u} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [TauCeti.Comodule ℂ B U] [AddCommGroup S] [Module ℂ S]
  [TauCeti.Comodule ℂ B S]

local notation "N" => P.k.comap Q.u.incl
local notation "Res" => Representations.restrictCompactFunctor (Q.compactLiePairRestriction hC)
local notation "Y" => (Res).obj X
local notation "C" => fun (Z : Representations (Q.compactLieAtLeviGroup hC)) n ↦
  Cochain N (S ⊗[ℂ] Z.V) n
local notation "cN" => Q.compactRadicalComodule hC hB
local notation "cC" => Representations.tensorCoefficientCochainCoaction hB cN (S := S)
local notation "M" => Representations.tensorCoefficientCochainMap hB cN (S := S)
local notation "ρ" => fun (Z : Representations (Q.compactLieAtLeviGroup hC)) ↦
  (LinearMap.lTensorHom S).comp (Z.action.comp Q.compactRadicalCompactIncl).toLinearMap
local notation "b" => (LieAlgebra.ad ℂ N).toLinearMap
local notation "δ" => fun Z n ↦ differential (ρ Z) b n

private def compactCoefficientInclusion (F : X.StableSubmodule) : F.asGK ⟶ X :=
  Representations.ofMap F.inclusion F.inclusion_intertwines

local notation "i" => compactCoefficientInclusion hC X

set_option maxHeartbeats 2300000 in
/-- A rational compact nilradical cycle with finite-dimensional source
lifts to a cycle supported on a finite-dimensional original compact
submodule of the ambient coefficient. -/
theorem exists_finiteCompactTensorCycleLift
    (n : ℕ) :
    let _ := cC (Y) n
    ∀ f : Hom ℂ B U (C (Y) n), (∀ u, δ (Y) n (f u) = 0) →
      ∃ F : X.StableSubmodule, FiniteDimensional ℂ F.asGK.V ∧
        let V := (Res).obj F.asGK
        let _ := cC V n
        ∃ g : Hom ℂ B U (C V n),
          (M ((Res).map (i F)) n).comp g = f ∧ ∀ u, δ V n (g u) = 0 := by
  dsimp only
  let _ := cC (Y) n
  intro f hf
  let _ := X.coaction
  obtain ⟨T, hT, hspan⟩ := exists_finite_subcomodule_cochain_range X.coaction n f.toLinearMap
  let F := Representations.stableSubmoduleOfFullCompact (P.compactLiePair_full hC) T
  let V := (Res).obj F.asGK
  let k := (Res).map (i F)
  let _ := cC V n
  let j := M k n
  have hi : Function.Injective (Representations.linearMap k) := Subtype.val_injective
  obtain ⟨g, hg⟩ := exists_factor_through_injective j
    (Representations.tensorCoefficientCochainMap_injective hB cN (S := S) k hi n) f
    (fun u ↦ hspan (LinearMap.mem_range_self f.toLinearMap u))
  have hj := Representations.tensorCoefficientCochainMap_injective hB cN (S := S) k hi (n + 1)
  refine ⟨F, hT, g, hg, fun u ↦ hj ?_⟩
  have hu : j (g u) = f u := DFunLike.congr_fun hg u
  calc
    M k (n + 1) (δ V n (g u)) = δ (Y) n (j (g u)) :=
      Representations.tensorCoefficientCochainMap_d hB cN (S := S) Q.compactRadicalCompactIncl k n (g u)
    _ = 0 := (congrArg (δ (Y) n) hu).trans (hf u)
    _ = M k (n + 1) 0 := map_zero _ |>.symm

end ClassicalFPP.ProperThetaStableParabolic
