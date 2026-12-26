import ClassicalFPP.SectionFiveQuaternionicSiegelHighest
import ClassicalFPP.SectionFourActualUnitarySigns
import ClassicalFPP.SectionFourCharacterTwistTypes

/-! Unitary directional witnesses in the actual original Siegel compact types. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable (p q : ℕ)
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "B" => quaternionicSiegelCompactLeviCoordinateAlgebra p q
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
private local instance : CommRing B := inferInstance
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification

variable (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
  (i₀ : Fin p ⊕ Fin q)
local notation "Q" => quaternionicSiegelProperParabolic p q α β hα hβ i₀
local notation "W" => originalQuaternionicCoordinateWeight p q

/-- A unitary directional witness supplies two occurring actual Levi types,
their exact highest weights, and opposite signs on their full isotypic spaces. -/
theorem quaternionicSiegel_directional_witness_types
    (C : BottomLayerCartan (originalQuaternionicCompactWeightData p q) Q)
    (Z : GKModule.{0} (Q).leviPair)
    (F : UnitarySignatureContext (originalQuaternionicSiegelPair p q) p q)
    (hcompact : ∀ μ hμ, (compactUnitaryFactorCoordinates p q).HasHighestWeight
      (F.compactType μ hμ) μ)
    (H : (quaternionicSiegelUnitaryModule p q α β hα hβ i₀ Z).InvariantHermitianForm F.conjugation)
    (μ : UnitaryWeight p q) (direction : UnitaryDirection) (i : Fin p) (j : Fin q)
    (hpos : F.PositiveOnModule (quaternionicSiegelUnitaryModule p q α β hα hβ i₀ Z) H μ)
    (hwit : F.DirectionalWitnessOnModule
      (quaternionicSiegelUnitaryModule p q α β hα hβ i₀ Z) H μ direction i j) :
    ∃ (hμ : μ.IsDominantIntegral) (hshift : (μ.shift direction i j).IsDominantIntegral),
      ∃ σ₀ σ₁ : LeviCompactType B,
        σ₀.Occurs Z.coaction ∧ σ₁.Occurs Z.coaction ∧
        C.IsLeviHighestWeight σ₀
          (W (Sum.elim (fun k ↦ (μ.top k : ℂ)) (fun k ↦ (μ.bottom k : ℂ)))) ∧
        C.IsLeviHighestWeight σ₁
          (W (Sum.elim (fun k ↦ ((μ.shift direction i j).top k : ℂ))
            (fun k ↦ ((μ.shift direction i j).bottom k : ℂ)))) ∧
        ∃ u ∈ σ₀.isotypic Z.coaction, ∃ v ∈ σ₁.isotypic Z.coaction,
          0 < (H.toForm u u).re ∧ (H.toForm v v).re < 0 ∧
            (H.toForm u u).re * (H.toForm v v).re < 0 := by
  let hsign := actualUnitary_directional_sign_vectors F _ H μ direction i j hpos hwit
  have hμ := hsign.choose
  have hshift := hsign.choose_spec.choose
  let u := hsign.choose_spec.choose_spec.choose
  have hu := hsign.choose_spec.choose_spec.choose_spec.1
  let hvectors := hsign.choose_spec.choose_spec.choose_spec.2
  let v := hvectors.choose
  have hv := hvectors.choose_spec.1
  have hp := hvectors.choose_spec.2.1
  have hn := hvectors.choose_spec.2.2.1
  have hop := hvectors.choose_spec.2.2.2
  let θ₀ := F.compactType μ hμ
  let θ₁ := F.compactType (μ.shift direction i j) hshift
  let σ₀ := quaternionicSiegelLeviType p q θ₀
  let σ₁ := quaternionicSiegelLeviType p q θ₁
  have hu' : u ∈ σ₀.isotypic Z.coaction :=
    (quaternionicSiegelLeviType_isotypic p q α β hα hβ i₀ θ₀ Z).symm ▸ hu
  have hv' : v ∈ σ₁.isotypic Z.coaction :=
    (quaternionicSiegelLeviType_isotypic p q α β hα hβ i₀ θ₁ Z).symm ▸ hv
  have hv0 : v ≠ 0 := by
    intro hz
    have he : (H.toForm v v).re = 0 := by rw [hz]; simp
    exact (ne_of_lt hn) he
  refine ⟨hμ, hshift, σ₀, σ₁, ?_, leviType_occurs_of_mem_isotypic σ₁ Z.coaction hv' hv0,
    quaternionicSiegelLeviType_highest p q α β hα hβ i₀ C θ₀ μ (hcompact _ _),
    quaternionicSiegelLeviType_highest p q α β hα hβ i₀ C θ₁ (μ.shift direction i j) (hcompact _ _),
    u, hu', v, hv', hp, hn, hop⟩
  exact (quaternionicSiegelLeviType_occurs p q α β hα hβ i₀ θ₀ Z).mpr hpos.choose_spec.1

end ClassicalFPP.SectionFive
