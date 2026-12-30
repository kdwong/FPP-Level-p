import AlgebraicFPP.Symplectic.QuaternionicCompactUnits
import AlgebraicFPP.Symplectic.QuaternionicRadicalShift
import AlgebraicFPP.Symplectic.WeightedTrace

/-! The actual compact Levi character of the shifted quaternionic weight. -/

noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix ClassicalFPP.SectionFour
open scoped Matrix Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive.Contents
open PolarRestriction
attribute [local instance 100] LieRing.ofAssociativeRing

variable {p q : ℕ}
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "I" => Fin p ⊕ Fin q
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "G" => ℂ ⊗[ℝ] g₀
local notation "P" => originalQuaternionicSymplecticCartanPair p q
local notation "E" => quaternionicSymplecticComplexification ε hε
local notation "H" => quaternionicFullCartan ε hε
local notation "T" => originalQuaternionicCompactCartan p q
local notation "a₀" => originalQuaternionicCompactCartanBasis p q
local notation "b" => originalQuaternionicFullWeightBasis p q
private local instance : IsKilling ℝ g₀ := quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ G := isKilling_complexification
private local instance : IsKilling ℂ (P).k := originalQuaternionicCompact_isKilling p q

variable (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
  (i₀ : Fin p ⊕ Fin q)
local notation "c" => quaternionicContentCoordinates α β
local notation "Q" => quaternionicContentProperParabolic α β hα hβ i₀
local notation "j" => LieSubalgebra.inclusion (Q).cartan_le_levi
local notation "a" => coordinateBasis p q
local notation "D" => realization α β hα hβ i₀
local notation "C" => quaternionicContentBottomLayerCartan α β hα hβ i₀
local notation "W" => Rows.compactWeight α β

def compactCharacter : (Q).l →ₗ[ℂ] ℂ := (weightedTrace (W)).comp (D).matrix.toLinearMap

local notation "f" => compactCharacter α β hα hβ i₀

theorem compactCharacter_lie (U V : (Q).l) (hU : U.val ∈ (P).k) :
    (f) ⁅U,V⁆ = 0 := by
  change weightedTrace (W) ((D).matrix ⁅U,V⁆) = _
  rw [(D).matrix.map_lie]
  apply weightedTrace_bracket
  intro i k hik
  have hc : (c) i = (c) k := by
    by_contra hn
    exact hik ((D).support U i k hn)
  have hs : Rows.side i = Rows.side k := by
    by_contra hn
    exact hik (compact_between_rows (p := p) (q := q) ⟨U.val,hU⟩ i k hn)
  exact Rows.weight_same hα hβ hc hs

theorem compactCharacter_cartan (ζ : Dual ℂ T)
    (hζ : originalQuaternionicRowWeight p q α β = ζ + (show Dual ℂ T from (C).noncompactShift))
    (Y : T) : (f) ((j) ((C).includeCompact Y)) = ζ Y := by
  let F := ((f).comp (j).toLinearMap).comp (C).includeCompact
  have he : F = ζ := by
    apply (a₀).ext
    intro i
    change weightedTrace (W) ((D).matrix ((j) ((a) i))) = ζ ((a₀) i)
    rw [matrix_unit,weightedTrace_single,if_pos rfl,lowest_eval α β hα hβ i₀ ζ hζ]
  exact LinearMap.congr_fun he Y

theorem compactCharacter_off (i k : I) (hik : i ≠ k)
    (hs : Rows.side i = Rows.side k) (Y : (Q).l) (hY : (D).matrix Y = single i k 1) :
    Y.val ∈ (P).k ∧ (f) Y = 0 := by
  have he := Fibre.centralizer_block (c) (quaternionicContentCoordinates_pos hα hβ)
    ((mem_levi α β hα hβ i₀ Y.val).mp Y.property)
  have hu : (E) Y.val = symplecticLevi (single i k 1) := he.trans (congrArg symplecticLevi hY)
  refine ⟨unit_compact Y.val i k hs hu,?_⟩
  change weightedTrace (W) ((D).matrix Y) = _
  rw [hY,weightedTrace_single,if_neg hik]

end ClassicalFPP.SectionFive.Contents
