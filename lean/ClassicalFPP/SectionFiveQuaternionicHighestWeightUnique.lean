import ClassicalFPP.SectionFiveQuaternionicProductHighestFactors
import ClassicalFPP.SectionFiveQuaternionicFactorHighestWeightUnique
import ClassicalFPP.SectionFiveQuaternionicBottomInput

/-! Uniqueness of the prescribed compact highest weight in the original quaternionic product. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open ClassicalFPP.RationalComodule TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable (p q : ℕ)
local notation "ε" => signaturePlaneSign (Fin (p + 1)) (Fin (q + 1))
local notation "hε" => signaturePlaneSign_square (Fin (p + 1)) (Fin (q + 1))
local notation "P" => originalQuaternionicSymplecticCartanPair (p + 1) (q + 1)
local notation "D" => originalQuaternionicCompactWeightData (p + 1) (q + 1)
local notation "W" => originalQuaternionicCompactWeightEquiv (p + 1) (q + 1)
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification
private local instance : AddCommGroup (P).k := inferInstance
private local instance : Module ℂ (P).k := inferInstance
attribute [local irreducible] originalQuaternionicCompactWeightEquiv

/-- The prescribed pair of dominant rows is the unique highest weight of its original compact type. -/
theorem originalQuaternionicCompact_highest_weight_unique
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (p + 1) (q + 1)))
    (a : Weight (p + 1)) (b : Weight (q + 1)) (ha : Antitone a) (hb : Antitone b)
    (hδ : (D).IsHighestWeight δ (originalQuaternionicRowWeight (p + 1) (q + 1) a b))
    (ψ : Module.Dual ℂ (D).h)
    (hψ : (D).IsHighestWeight δ ψ) :
    ψ = originalQuaternionicRowWeight (p + 1) (q + 1) a b := by
  let hd := originalQuaternionic_compactType_product_decomposition p q δ
  let τ := hd.choose
  let η := hd.choose_spec.choose
  have hprod := hd.choose_spec.choose_spec
  let w := (W).symm ψ
  have hψ' : (D).IsHighestWeight δ (W (w.1, w.2)) :=
    Eq.mpr (congrArg ((D).IsHighestWeight δ) ((W).apply_symm_apply ψ)) hψ
  have hab := originalQuaternionic_productType_highest_factors p q τ η δ hprod
    (minusculeRowWeight (fun i ↦ (a i : ℂ))) (minusculeRowWeight (fun j ↦ (b j : ℂ))) hδ
  have hw := originalQuaternionic_productType_highest_factors p q τ η δ hprod w.1 w.2 hψ'
  have hleft := originalCompactType_highest_weight_unique τ a ha hab.1 w.1 hw.1
  have hright := originalCompactType_highest_weight_unique η b hb hab.2 w.2 hw.2
  have hpair : w = (minusculeRowWeight (fun i ↦ (a i : ℂ)),
      minusculeRowWeight (fun j ↦ (b j : ℂ))) := Prod.ext hleft hright
  exact ((W).apply_symm_apply ψ).symm.trans (congrArg (fun z ↦ W z) hpair)

/-- Lowestness of the compact type gives the minimum for its separately prescribed highest weight. -/
theorem originalQuaternionic_lowest_cost_le
    {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : RationalRepresentation
      (quaternionicCompactProductCoordinateAlgebra (p + 1) (q + 1)) V)
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (p + 1) (q + 1)))
    (a : Weight (p + 1)) (b : Weight (q + 1)) (ha : Antitone a) (hb : Antitone b)
    (hlow : (D).IsLowest ρ δ)
    (hδ : (D).IsHighestWeight δ (originalQuaternionicRowWeight (p + 1) (q + 1) a b))
    (σ : CompactType (quaternionicCompactProductCoordinateAlgebra (p + 1) (q + 1)))
    (ν : Module.Dual ℂ (D).h)
    (hσ : σ.Occurs ρ) (hν : (D).IsHighestWeight σ ν) :
    (D).cost (originalQuaternionicRowWeight (p + 1) (q + 1) a b) ≤ (D).cost ν := by
  have he := originalQuaternionicCompact_highest_weight_unique p q δ a b ha hb hδ
    hlow.2.choose hlow.2.choose_spec.1
  exact (congrArg (fun w ↦ (D).cost w ≤ (D).cost ν) he).mp
    (hlow.2.choose_spec.2 σ ν hσ hν)

end ClassicalFPP.SectionFive
