import AlgebraicFPP.Symplectic.CompactAxisWeights
import AlgebraicFPP.Symplectic.QuaternionicContentCoefficient
import AlgebraicFPP.Symplectic.CompactScalarOccurrence

/-! The compact type of the fine Levi is detected by the action
of the compact matrix units. -/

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
open Langlands.HarishChandra
variable {X : HC.{0} (quaternionicSymplecticPresentation p q).pair}
  {lam : Dual ℂ (originalQuaternionicCompactCartan p q)}
  (Z : ABPTV.CorrespondingLeviDatum
    (quaternionicContentBottomLayerCartan α β hα hβ i₀) X
    (originalQuaternionicRowWeight p q α β) lam)

private theorem compact_unit_of_entry (U : (Q).l) (hU : U.val ∈ (P).k)
    (i k : I) (hik : i ≠ k) (hu : (D).matrix U i k ≠ 0) :
    ((c) i = (c) k ∧ Rows.side i = Rows.side k) ∧
      ∃ Y : (Q).l, Y.val ∈ (P).k ∧ (D).matrix Y = single i k 1 ∧
        compactCharacter α β hα hβ i₀ Y = 0 := by
  have hc : (c) i = (c) k := Classical.byContradiction fun h ↦ hu ((D).support U i k h)
  have hs : Rows.side i = Rows.side k :=
    Classical.byContradiction fun h ↦ hu (compact_between_rows (p := p) (q := q) ⟨U.val,hU⟩ i k h)
  have supp : Fibre.Supported (c) (single i k 1) := by
    intro u v huv
    apply single_apply_of_ne
    rintro ⟨rfl,rfl⟩
    exact huv hc
  obtain ⟨Y,hY⟩ := (D).onto _ supp
  obtain ⟨hK,hf⟩ := compactCharacter_off α β hα hβ i₀ i k hik hs Y hY
  exact ⟨⟨hc,hs⟩,Y,hK,hY,hf⟩

/-- On the content Levi, a nonzero vector with the prescribed
diagonal actions, killed by the compact off-diagonal matrix units,
exhibits the compact type selected by the weight shift. -/
theorem occurs_of_units (M : Representations.{0} (Q).leviPair)
    (w : M.V) (hw : w ≠ 0)
    (hd : ∀ i, M.action ((j) ((a) i)) w = (W) i • w)
    (ho : ∀ i k, i ≠ k → (c) i = (c) k → Rows.side i = Rows.side k →
      ∀ Y, (D).matrix Y = single i k 1 → M.action Y w = 0) :
    Z.lowestType.Occurs M.coaction := by
  exact (C).occurs_of_axis_weights M Z.lowestType Z.lowestWeight Z.lowest.2.1
    (compactCharacter α β hα hβ i₀) (compactCharacter_lie α β hα hβ i₀)
    (compactCharacter_cartan α β hα hβ i₀ Z.lowestWeight Z.weight_shift)
    (D).matrix.toLinearMap (D).inj (a₀) (matrix_unit α β hα hβ i₀)
    (W) (lowest_eval α β hα hβ i₀ Z.lowestWeight Z.weight_shift)
    (fun i k ↦ (c) i = (c) k ∧ Rows.side i = Rows.side k)
    (compact_unit_of_entry α β hα hβ i₀)
    w hw hd (fun i k hik h ↦ ho i k hik h.1 h.2)

end ClassicalFPP.SectionFive.Contents
