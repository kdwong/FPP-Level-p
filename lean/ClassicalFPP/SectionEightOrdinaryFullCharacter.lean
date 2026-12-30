import ClassicalFPP.SectionEightOrdinaryInfinitesimal
import AlgebraicFPP.InducingFunctionalPositive

/-! Central character on the full minimal series. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
namespace DiagonalChamber

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P}
  {n r δ : ℕ} {C : StarCoordinates D n} {x : Fin n → ℝ} (T : DiagonalChamber C x)
local notation "𝔤" => ℂ ⊗[ℝ] g
open StarCoordinates
variable (hd : n = 2*(r+1) + δ)
local notation "a" i:arg => planeFirst hd i
local notation "b" i:arg => planeSecond hd i
local notation "E₀" i:arg => C.splitPositive hd i
local notation "F₀" i:arg => C.splitNegative hd i
local notation "H₀" i:arg => T.embed (C.splitCoroot hd i)
local notation "A₀" i:arg => C.splitAxis hd i
variable (hδ : δ ≤ 1) (t : ℂ) (ξ : Fin (r+1) → ℝ)
local notation "I" => Fin (r+1)
local notation "q" => C.splitParabolic hd
local notation "H" => T.element (splitHeight (r+1))
local notation "W" => T.inducingWeight hd t ξ
open ABPTV Langlands.HarishChandra RationalComodule

variable [P.pairCoordinates.Presentation]
include hδ in

/-- The infinitesimal character is defined on the entire normalized
ordinary series, even before any finite generation assertion. -/
theorem ordinary_full_character (S : Representations.{0} P.pairCoordinates)
    (f : Module.Dual ℂ S.V)
    (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
    (hsep : ∀ v w, (∀ k, f (S.compactAction k v) = f (S.compactAction k w)) → v = w)
    (hdif : ∀ Z : q, ∀ v, f (S.action Z.val v) =
        (splitExponent δ ξ (C.axial hd Z.val) + C.residualTrace hd t Z.val) * f v) :
    HasInfinitesimalCharacter S.action
      (T.ordinaryCartan.centralCharacter (T.ordinaryParameter hd t ξ)) := by
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) :=
    Module.Finite.of_injective P.inclusion.toLinearMap P.injective_inclusion
  obtain ⟨U,hcen,hu,hU,hv⟩ := T.exists_plane_cayley hd hδ
  have hh := T.ordinary_cartan_mem hd U hU
  have hn := T.ordinary_positive_mem hd hδ U hU
  refine infinitesimal_character_of_inner_cartan S.action (fun k ↦ S.compactAction k) f
    T.ordinaryCartan (T.ordinaryParameter hd t ξ) U.symm hcen.symm hsep
    (compact_central_commute S hK) ?_ ?_
  · intro Z v
    rw [ordinaryParameter,sub_add_cancel]
    exact (hdif ⟨_,hh Z⟩ v).trans
      (congrArg (· * f v) (T.cayley_inducing_weight hd hδ t ξ U hu hU hv Z))
  exact covariant_vanishes_on_positive S.action f T.ordinaryCartan hdif U.symm hh hn

end DiagonalChamber

end ClassicalFPP.SectionEight
