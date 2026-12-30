import AlgebraicFPP.Symplectic.QuaternionicGradingRoots
import AlgebraicFPP.Symplectic.QuaternionicFineSymmetry
import AlgebraicFPP.Symplectic.QuaternionicRows
import AlgebraicFPP.Symplectic.SelectedParameter
import AlgebraicFPP.Symplectic.QuaternionicLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.ExternalQuaternionicParameters

/-! Common signed coordinates for the fine Cartan and its singularizations. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.SectionThree
open ClassicalFPP.SectionFour TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive

private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

local notation "K[" r "," t "]" => quaternionicCompactProductCoordinateAlgebra r t
local notation "D[" r "," t "]" => originalQuaternionicCompactWeightData r t
local notation "P[" r "," t "]" => originalQuaternionicSymplecticCartanPair r t

variable {p q : ℕ} (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)

  (X : HC.{0} (quaternionicSymplecticPresentation p q).pair)
  (μ : CompactType (quaternionicCompactProductCoordinateAlgebra p q)) (hX : (ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X).IsIrreducible)
  (hlow : (originalQuaternionicCompactWeightData p q).IsLowest (ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X).coaction μ)
  (hμ : (originalQuaternionicCompactWeightData p q).IsHighestWeight μ
    (originalQuaternionicRowWeight p q α β))
  (h23 : ABPTV.Theorem23Statement (originalQuaternionicSymplecticCartanPair p q))
  (i₀ : Fin p ⊕ Fin q)
local notation "I" => quaternionicContentBottomLayerInput α β hα hβ i₀ X μ hX hlow hμ
local notation "v" => selectedCoordinates (I) h23 (originalQuaternionicFullWeightBasis p q)
local notation "c" => quaternionicContentCoordinates α β
local notation "C" => quaternionicContentCompatiblePositiveCartan α β hα hβ
local notation "b" => originalQuaternionicFullWeightBasis p q
local notation "Q" => quaternionicContentProperParabolic α β hα hβ i₀
local notation "T₀" => quaternionicContentBottomLayerCartan α β hα hβ i₀
local notation "Z" => (T₀).selectedAtFineParameter (I) h23

/-- The restored joint character determines a unique multiset of pairs
and of unmatched entries. The Weyl permutation and the ordering of
parameters of equal compact weight do not affect these multisets. -/
theorem fine_coordinates
    (hr : ∀ i, ((b).repr ((Z).parameter + (Q).rhoU) i).im = 0) :
    ∃! f : CartanData, HasFineRows α β hα hβ X f ∧ f.Rows (c) ∧ f.Spectrum (c) (v) := by
  obtain ⟨f,⟨rows,spec⟩,_⟩ :=
    Contents.fine_cartan α β hα hβ i₀ (X := X)
      (lam := originalQuaternionicContentWeight p q α β) (Z)
  have hf : HasFineRows α β hα hβ X f := ⟨i₀,(Z),hr,rows,spec⟩
  exact ⟨f,⟨hf,rows,spec⟩,fun g hg ↦ CartanData.eq_of_spectrum hg.2.1 rows hg.2.2 spec⟩

local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)

include hα hβ in
private theorem cut_nonnegative (t : ℝ) (a : (C).h.root)
    (ha : 0 ≤ (a.1 (quaternionicFullCartanParameter ε hε (c))).re) :
    0 ≤ (a.1 (quaternionicFullCartanParameter ε hε
      (fun j ↦ if t ≤ (c) j then 1 else 0))).re := by
  refine LowerAxes.root_nonnegative α β hα hβ _ (fun i ↦ ?_) ?_ a ha
  · split <;> norm_num
  intro i j hij
  split_ifs <;> linarith

/-- Simultaneously realize the shifted parameter of the selected inducing
module at every proper coarsening determined by a cut of the compact
coordinates. -/
theorem parameter_stages :
    QuaternionicStages α β hα hβ X (v) := by
  intro t _ d hp
  rw [quaternionicGradedParabolic_eq_fullRoot] at hp
  obtain ⟨B, _, _, Q', T, Z', e, hg, he⟩ :=
    (T₀).selected_outer_stages (I) h23 (quaternionicFullCartanParameter ε hε d)
    (quaternionicDiagonalGrading_imaginary_compact ε hε d)
    (quaternionicFullCartan_root_grading_real ε hε d) (cut_nonnegative α β hα hβ t) hp
  letI := T
  exact ⟨B, _, _, Q', T, Z', e, hg, fun j ↦ congrArg (fun w ↦ ((b).repr w j).re) he⟩

end ClassicalFPP.SectionFive
