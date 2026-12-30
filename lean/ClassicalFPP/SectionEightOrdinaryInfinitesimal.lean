import ClassicalFPP.SectionEightInducingWeight
import AlgebraicFPP.InducingPositive

/-! Infinitesimal character of the normalized minimal series with given determinant exponent. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.DiagonalChamber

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

/-- The parameter of the split series in the usual positive system. -/
def ordinaryParameter : Module.Dual ℂ T.ordinaryCartan.h :=
  T.inducingWeight hd t ξ - (show Module.Dual ℂ T.cartan.h from T.ordinaryCartan.rho)

variable {R : P.pairCoordinates.Presentation} {Y X : HC.{0} R.pair}
  {G : CharacterCoefficient R Y} {M : Subgroup R.K}

include hδ in
theorem ordinary_infinitesimal_character
    (hK : ∀ a₁ : ℂ ⊗[ℝ] A, a₁ * a₁ = a₁ → a₁ = 0 ∨ a₁ = 1)
    (hG : G.InducingEvaluation M (q)
      (fun V ↦ splitExponent δ ξ (C.axial hd V.val) + C.residualTrace hd t V.val) X) :
    HasInfinitesimalCharacter Y.obj.lieAction
      (T.ordinaryCartan.centralCharacter (T.ordinaryParameter hd t ξ)) := by
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) :=
    Module.Finite.of_injective P.inclusion.toLinearMap P.injective_inclusion
  obtain ⟨U,hcen,hu,hU,hv⟩ := T.exists_plane_cayley hd hδ
  have hh := T.ordinary_cartan_mem hd U hU
  have hn := T.ordinary_positive_mem hd hδ U hU
  refine hG.infinitesimal_character T.ordinaryCartan (T.ordinaryParameter hd t ξ)
    hK U.symm hcen.symm hh hn ?_ (hG.zero_positive T.ordinaryCartan U.symm hh hn)
  intro Z
  rw [ordinaryParameter,sub_add_cancel]
  exact T.cayley_inducing_weight hd hδ t ξ U hu hU hv Z

end ClassicalFPP.SectionEight.DiagonalChamber
