import AlgebraicFPP.Symplectic.QuaternionicScalarOccurrence
import AlgebraicFPP.Symplectic.LowerRowWeights
import AlgebraicFPP.Symplectic.SeparatingFactor
import AlgebraicFPP.Symplectic.FibreRestriction

/-! Occurrence of the required compact type on restriction to a direct factor. -/

noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix ClassicalFPP.SectionFour
open scoped Matrix Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3850000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive.Contents
open PolarRestriction
attribute [local instance 100] LieRing.ofAssociativeRing

variable {p q r t : ℕ}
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
private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))
open SymplecticSum

variable (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
  (i₀ : Fin p ⊕ Fin q)
local notation "c" => quaternionicContentCoordinates α β
local notation "Q" => quaternionicContentProperParabolic α β hα hβ i₀
local notation "j" => LieSubalgebra.inclusion (Q).cartan_le_levi
local notation "a" => coordinateBasis p q

local notation "D" => realization α β hα hβ i₀
variable (γ : Weight r) (η : Weight t) (hγ : Antitone γ) (hη : Antitone η)
  (k₀ : Fin r ⊕ Fin t)
local notation "J" => Fin r ⊕ Fin t
local notation "c₁" => quaternionicContentCoordinates γ η
local notation "Q₁" => quaternionicContentProperParabolic γ η hγ hη k₀
local notation "b₁" => originalQuaternionicFullWeightBasis r t
local notation "a₁" => coordinateBasis r t
local notation "D₁" => realization γ η hγ hη k₀

local notation "C" => quaternionicContentBottomLayerCartan α β hα hβ i₀
local notation "j₁" => LieSubalgebra.inclusion (Q₁).cartan_le_levi
open Langlands.HarishChandra

variable {X : HC.{0} (quaternionicSymplecticPresentation p q).pair}
  {Y : HC.{0} (quaternionicSymplecticPresentation r t).pair}
  (Z : ABPTV.CorrespondingLeviDatum
    (quaternionicContentBottomLayerCartan α β hα hβ i₀) X
    (originalQuaternionicRowWeight p q α β) (originalQuaternionicContentWeight p q α β))
  (Z₁ : ABPTV.CorrespondingLeviDatum
    (quaternionicContentBottomLayerCartan γ η hγ hη k₀) Y
    (originalQuaternionicRowWeight r t γ η) (originalQuaternionicContentWeight r t γ η))


/-- The compact line in the larger module survives in some projection
to the chosen factor. The action on its image is the required character
of the smaller compact Levi. -/
theorem lower_occurrence (d : Fibre.Selection (c) (c₁))
    {flip : Bool} (he : RowAxes flip d.axis)
    {S : Set ℝ} (hS : IsLowerSet S)
    (hsel : ∀ i, (c) i ∈ S ↔ i ∈ Set.range d.axis)
    (hw : ∀ i, Sum.elim γ η i = Sum.elim α β (d.axis i))
    (M : Representations.{0} (Q₁).leviPair)
    (g : Z.inducing.V →ₗ[ℂ] M.V) (hn : g ≠ 0)
    (hL : ∀ x v, g (Z.inducing.action (d.inclusion (D) (D₁) x) v) = M.action x (g v)) :
    Z₁.lowestType.Occurs M.coaction := by
  let e := (C).compactLeviLieEquiv
  letI := Module.Finite.of_injective e.toLinearEquiv.toLinearMap e.injective
  obtain ⟨v,π,hv,hd,ho⟩ := coefficient α β hα hβ i₀ Z
  have hv' : v ≠ 0 := fun h ↦ hv ((congrArg π h).trans (map_zero _))
  obtain ⟨f,hf,hfL⟩ := Z.inducing.factor_maps_separate (d.inclusion (D) (D₁)) M.action
    (C).leviPoints (C).leviConnected Z.irreducible
    (d.project (D) (D₁)) (d.section_apply (D) (D₁)) (d.commutes (D) (D₁)) g hn hL v hv'
  have unit (i k : J) (A : (Q₁).l) (hA : (D₁).matrix A = single i k 1) :
      (D).matrix (d.inclusion (D) (D₁) A) = single (d.axis i) (d.axis k) 1 := by
    change (D).matrix (d.extension (D) (D₁) A) = _
    rw [d.extension_matrix,hA,Fibre.extend_single]
    rfl
  refine occurs_of_units γ η hγ hη k₀ Z₁ M (f v) hf ?_ ?_
  · intro i
    have hu : d.inclusion (D) (D₁) ((j₁) ((a₁) i)) = (j) ((a) (d.axis i)) := by
      apply (D).inj
      exact (unit i i _ (matrix_unit γ η hγ hη k₀ i)).trans
        (matrix_unit α β hα hβ i₀ (d.axis i)).symm
    have hc : Rows.labels γ η = Rows.labels α β ∘ d.axis :=
      (funext d.weight).symm
    have hw' := LowerAxes.compact_weight he hS hsel hw hc i
    exact (hfL _ v).symm.trans ((congrArg f ((congrArg
      (fun x : (Q).l ↦ Z.inducing.action x v) hu).trans (hd (d.axis i)).1)).trans
      ((f.map_smul _ _).trans (congrArg (fun scalar : ℂ ↦ scalar • f v) hw')))
  · intro i k hik hk hs A hA
    have heq : (c) (d.axis i) = (c) (d.axis k) :=
      (d.weight i).trans (hk.trans (d.weight k).symm)
    have hz := (ho (d.axis i) (d.axis k) (d.inj.ne hik) heq
      (LowerAxes.same_side he i k hs) _ (unit i k A hA)).1
    exact (hfL A v).symm.trans
      ((congrArg f (hz.trans (zero_smul ℂ v))).trans (map_zero f))

end ClassicalFPP.SectionFive.Contents
