import ClassicalFPP.SectionFiveQuaternionicProductHighestFactors
import ClassicalFPP.SectionFiveQuaternionicRowWeight
import ClassicalFPP.SectionFiveQuaternionicCompactZeroHighest
import ClassicalFPP.RationalProductTrivialFactor

/-! The original compact type of highest weight (0 | lambda) is its negative symplectic factor. -/

noncomputable section
open LieAlgebra ClassicalFPP.SectionFour ClassicalFPP.SectionSix Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

variable (p q : ℕ)
local notation "A₁" => quaternionicCompactCoordinateAlgebra (p + 1)
local notation "A₂" => quaternionicCompactCoordinateAlgebra (q + 1)
local notation "P" => originalQuaternionicSymplecticCartanPair (p + 1) (q + 1)
local notation "D" => originalQuaternionicCompactWeightData (p + 1) (q + 1)
local notation "W" => originalQuaternionicCompactWeightEquiv (p + 1) (q + 1)
local notation "ε" => signaturePlaneSign (Fin (p + 1)) (Fin (q + 1))
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification
private local instance : AddCommGroup (P).k := inferInstance
private local instance : Module ℂ (P).k := inferInstance

/-- The original source compact type has the prescribed negative factor,
and its full original product action is the inflated action of that factor. -/
theorem originalQuaternionic_zero_left_factor
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (p + 1) (q + 1)))
    (lam : Weight (q + 1))
    (hδ : (D).IsHighestWeight δ
      (originalQuaternionicRowWeight (p + 1) (q + 1) (fun _ ↦ 0) lam)) :
    ∃ η : CompactType A₂,
      OriginalCompactTypeHighest q η (minusculeRowWeight (fun i ↦ (lam i : ℂ))) ∧
        ∃ E : (Fin δ.dim → ℂ) ≃ₗ[ℂ] (Fin η.dim → ℂ),
          ∀ (k : (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (p + 1) (q + 1)) →ₐ[ℂ] ℂ)
            (w : Fin δ.dim → ℂ),
            E (atPoint k δ.action w) =
              atPoint (k.comp (productCoordinateInr A₁ A₂).toAlgHom) η.action (E w) := by
  obtain ⟨τ, η, hprod⟩ := originalQuaternionic_compactType_product_decomposition p q δ
  have hz : minusculeRowWeight (fun _ : Fin (p + 1) ↦ (0 : ℂ)) = 0 := by
    simp [minusculeRowWeight]
  have hδ' : (D).IsHighestWeight δ (W (0, minusculeRowWeight (fun i ↦ (lam i : ℂ)))) := by
    simpa only [originalQuaternionicRowWeight, Nat.cast_zero, Int.cast_zero, hz] using hδ
  have hf := originalQuaternionic_productType_highest_factors p q τ η δ hprod _ _ hδ'
  obtain ⟨e, he⟩ := originalCompactType_zero_highest_trivial p τ hf.1
  obtain ⟨E, hE⟩ := rationalProductCompactType_trivial_left τ η δ hprod e he
  exact ⟨η, hf.2, E, hE⟩

end ClassicalFPP.SectionFive
