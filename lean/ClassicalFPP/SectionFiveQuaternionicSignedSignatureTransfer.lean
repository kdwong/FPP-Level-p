import AlgebraicFPP.HCBottomLayerApplications
import AlgebraicFPP.Symplectic.QuaternionicLevis
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.SectionFiveQuaternionicContentParabolicStructure
import ClassicalFPP.SectionFiveQuaternionicSignedHighestNeighbor
import ClassicalFPP.BottomLayerApplications
import ClassicalFPP.SectionFiveQuaternionicRowWeight
import ClassicalFPP.SectionFiveQuaternionicProductHighestFactors
import ClassicalFPP.SectionFourShiftedLowestTransfer

/-! First-level signature transfer for an admissible signed quaternionic compact neighbour. -/

noncomputable section
open Langlands.HarishChandra

set_option quotPrecheck false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable (p q : ℕ)

/-- The compact weight change associated with one signed change in each row. -/
def originalQuaternionicSignedShift
    (s : Fin p ⊕ Fin p) (t : Fin q ⊕ Fin q) :
    Module.Dual ℂ (originalQuaternionicCompactCartan p q) :=
  originalQuaternionicCompactWeightEquiv p q
    (minusculeSignedWeight s, minusculeSignedWeight t)

theorem originalQuaternionicRowWeight_add_signedShift
    (α : Weight p) (β : Weight q)
    (s : Fin p ⊕ Fin p) (t : Fin q ⊕ Fin q) :
    originalQuaternionicRowWeight p q α β + originalQuaternionicSignedShift p q s t =
      originalQuaternionicCompactWeightEquiv p q
        (minusculeRowWeight (fun i ↦ (α i : ℂ)) + minusculeSignedWeight s,
          minusculeRowWeight (fun j ↦ (β j : ℂ)) + minusculeSignedWeight t) := by
  exact (map_add (originalQuaternionicCompactWeightEquiv p q)
    (minusculeRowWeight (fun i ↦ (α i : ℂ)),
      minusculeRowWeight (fun j ↦ (β j : ℂ)))
    (minusculeSignedWeight s, minusculeSignedWeight t)).symm

variable (α : Weight (p + 1)) (β : Weight (q + 1))
  (hα : Antitone α) (hβ : Antitone β)

local notation "P" => originalQuaternionicSymplecticCartanPair (p + 1) (q + 1)
local notation "D" => originalQuaternionicCompactWeightData (p + 1) (q + 1)

private local instance : IsKilling ℝ
    (quaternionicSymplecticRealLie
      (signaturePlaneSign (Fin (p + 1)) (Fin (q + 1)))) :=
  quaternionicSymplecticRealLie_isKilling _
    (signaturePlaneSign_square (Fin (p + 1)) (Fin (q + 1)))

private local instance : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie
      (signaturePlaneSign (Fin (p + 1)) (Fin (q + 1)))) :=
  isKilling_complexification

variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {Q : ProperThetaStableParabolic
    (originalQuaternionicSymplecticCartanPair (p + 1) (q + 1)) B}

include hα hβ in
/-- An opposite-sign pair in the selected Levi constituent transfers to
the first noncompact level whenever its shifted compact weight comes from
an admissible signed change in the two quaternionic rows. -/
theorem originalQuaternionic_signed_first_level_indefinite
    (C : BottomLayerCartan D Q)
    {X : HC.{0} (quaternionicSymplecticPresentation (p + 1) (q + 1)).pair}
    (I : ABPTV.BottomLayerInput C X) (h23 : ABPTV.Theorem23Statement P)
    (τ : CompactType (quaternionicCompactCoordinateAlgebra (p + 1)))
    (η : CompactType (quaternionicCompactCoordinateAlgebra (q + 1)))
    (hprod : SectionFour.IsRationalProductCompactType τ η I.lowestType)
    (hτ : OriginalCompactTypeHighest p τ
      (minusculeRowWeight (fun k ↦ (α k : ℂ))))
    (hη : OriginalCompactTypeHighest q η
      (minusculeRowWeight (fun k ↦ (β k : ℂ))))
    (hI : I.weight = originalQuaternionicRowWeight (p + 1) (q + 1) α β)
    (s : Fin (p + 1) ⊕ Fin (p + 1))
    (t : Fin (q + 1) ⊕ Fin (q + 1))
    (hs : Antitone (minusculeShift α s) ∧
      ∀ k, 0 ≤ minusculeShift α s k)
    (ht : Antitone (minusculeShift β t) ∧
      ∀ k, 0 ≤ minusculeShift β t k)
    (H : ABPTV.InvariantHermitianForm (quaternionicSymplecticPresentation (p + 1) (q + 1)) X) (hH : H.Nondegenerate)
    (b : (I.selectedLevi h23).LeviForm) (hb : b.toForm.Nondegenerate)
    (σ : LeviCompactType B)
    (hσ : σ.Occurs (I.selectedLevi h23).inducing.coaction)
    (hσweight : C.IsLeviHighestWeight σ
      ((I.selectedLevi h23).lowestWeight +
        (show C.Weight from originalQuaternionicSignedShift (p + 1) (q + 1) s t)))
    (hdom : C.compactDominant
      (I.weight + (show C.Weight from originalQuaternionicSignedShift
        (p + 1) (q + 1) s t)))
    (u : (I.selectedLevi h23).lowestType.isotypic
      (I.selectedLevi h23).inducing.coaction)
    (v : σ.isotypic (I.selectedLevi h23).inducing.coaction)
    (hopposite : (b.toForm u u).re * (b.toForm v v).re < 0) :
    IndefiniteOn H.toForm (ABPTV.firstLevel (quaternionicSymplecticPresentation (p + 1) (q + 1)) D X) := by
  obtain ⟨θ, hθ, hn⟩ := originalQuaternionic_signed_highest_neighbor_of_base
    p q τ η I.lowestType hprod α β hα hβ hτ hη s t hs ht
  have hw : I.weight + (show C.Weight from originalQuaternionicSignedShift
      (p + 1) (q + 1) s t) =
      originalQuaternionicCompactWeightEquiv (p + 1) (q + 1)
        (minusculeRowWeight (fun k ↦ (α k : ℂ)) + minusculeSignedWeight s,
          minusculeRowWeight (fun k ↦ (β k : ℂ)) + minusculeSignedWeight t) := by
    calc
      I.weight + (show C.Weight from originalQuaternionicSignedShift
          (p + 1) (q + 1) s t) =
          (show C.Weight from originalQuaternionicRowWeight (p + 1) (q + 1) α β) +
            (show C.Weight from originalQuaternionicSignedShift
              (p + 1) (q + 1) s t) :=
        congrArg (fun w : C.Weight ↦ w + (show C.Weight from
          originalQuaternionicSignedShift (p + 1) (q + 1) s t)) hI
      _ = _ := originalQuaternionicRowWeight_add_signedShift
        (p + 1) (q + 1) α β s t
  exact I.first_level_indefinite h23 H hH b hb σ θ
    (originalQuaternionicSignedShift (p + 1) (q + 1) s t)
    hσ hσweight hdom (hw ▸ hθ) hn u v hopposite

set_option maxHeartbeats 600000 in
include hα hβ in
/-- The same signature deduction for every lowest type in the selected
Levi module; a rational product factorization is constructed internally. -/
theorem originalQuaternionic_signed_shifted_first_level_indefinite
    (C : BottomLayerCartan D Q)
    {X : HC.{0} (quaternionicSymplecticPresentation (p + 1) (q + 1)).pair}
    (I : ABPTV.BottomLayerInput C X) (h23 : ABPTV.Theorem23Statement P)
    (s : Fin (p + 1) ⊕ Fin (p + 1)) (t : Fin (q + 1) ⊕ Fin (q + 1))
    (hs : Antitone (minusculeShift α s) ∧ ∀ k, 0 ≤ minusculeShift α s k)
    (ht : Antitone (minusculeShift β t) ∧ ∀ k, 0 ≤ minusculeShift β t k)
    (H : ABPTV.InvariantHermitianForm (quaternionicSymplecticPresentation (p + 1) (q + 1)) X) (hH : H.Nondegenerate)
    (b : (I.selectedLevi h23).LeviForm) (hb : b.toForm.Nondegenerate)
    (σ₀ σ₁ : LeviCompactType B)
    (h₀ : C.IsLeviLowest (I.selectedLevi h23).inducing σ₀
      ((I.selectedLevi h23).lowestWeight +
        ((show C.Weight from originalQuaternionicRowWeight (p + 1) (q + 1) α β) - I.weight)))
    (h₁ : σ₁.Occurs (I.selectedLevi h23).inducing.coaction)
    (h₁weight : C.IsLeviHighestWeight σ₁
      ((I.selectedLevi h23).lowestWeight +
        ((show C.Weight from originalQuaternionicRowWeight (p + 1) (q + 1) α β) +
          (show C.Weight from originalQuaternionicSignedShift (p + 1) (q + 1) s t) - I.weight)))
    (hdom₀ : C.compactDominant (originalQuaternionicRowWeight (p + 1) (q + 1) α β))
    (hdom₁ : C.compactDominant
      ((show C.Weight from originalQuaternionicRowWeight (p + 1) (q + 1) α β) +
        (show C.Weight from originalQuaternionicSignedShift (p + 1) (q + 1) s t)))
    (u : σ₀.isotypic (I.selectedLevi h23).inducing.coaction)
    (v : σ₁.isotypic (I.selectedLevi h23).inducing.coaction)
    (hopposite : (b.toForm u u).re * (b.toForm v v).re < 0) :
    IndefiniteOn H.toForm (ABPTV.firstLevel (quaternionicSymplecticPresentation (p + 1) (q + 1)) D X) := by
  let η₀ : C.Weight := originalQuaternionicRowWeight (p + 1) (q + 1) α β
  let Δ : C.Weight := originalQuaternionicSignedShift (p + 1) (q + 1) s t
  have hw : η₀ + Δ = originalQuaternionicCompactWeightEquiv (p + 1) (q + 1)
      (minusculeRowWeight (fun k ↦ (α k : ℂ)) + minusculeSignedWeight s,
        minusculeRowWeight (fun k ↦ (β k : ℂ)) + minusculeSignedWeight t) :=
    originalQuaternionicRowWeight_add_signedShift (p + 1) (q + 1) α β s t
  have hneighbor (δ₀ : CompactType (quaternionicCompactProductCoordinateAlgebra (p + 1) (q + 1)))
      (hδ₀ : (D).IsHighestWeight δ₀ η₀) :
      ∃ δ₁, (D).IsHighestWeight δ₁ (η₀ + Δ) ∧ (D).IsNeighbor δ₀ δ₁ := by
    let hn := originalQuaternionic_signed_highest_neighbor p q δ₀ α β hα hβ hδ₀ s t hs ht
    exact ⟨hn.choose, Eq.mpr (congrArg ((D).IsHighestWeight hn.choose) hw) hn.choose_spec.1,
      hn.choose_spec.2⟩
  exact SectionFour.first_level_indefinite_of_shifted_lowest_of_exists_neighbor I h23
    H hH b hb σ₀ σ₁ η₀ (η₀ + Δ) h₀ h₁ h₁weight hdom₀ hdom₁ hneighbor u v hopposite

end ClassicalFPP.SectionFive
