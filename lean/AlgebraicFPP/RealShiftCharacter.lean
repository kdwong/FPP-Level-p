import AlgebraicFPP.HermitianCartanCharacter
import ClassicalFPP.RestrictedSignedRootNorm
import ClassicalFPP.SectionSixDominantCharacter

/-! The real form of a shifted central character. -/

noncomputable section
open Module LieAlgebra LieModule Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
open scoped TensorProduct ComplexConjugate Classical
set_option autoImplicit false
set_option maxRecDepth 3100
set_option maxHeartbeats 410000
set_option quotPrecheck false

namespace ClassicalFPP.ProperThetaStableParabolic
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g V : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [AddCommGroup V] [Module ℂ V]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A g}
  (Q : ProperThetaStableParabolic P B)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "j" => TauCeti.UniversalEnvelopingAlgebra.map ℂ Q.l.incl
local notation "adj" => complexEnvelopingAdjoint g
local notation "ι₀" => UniversalEnvelopingAlgebra.ι ℂ


theorem rhoU_mem_real : Q.rhoU ∈ Q.C.rootSystem.rootSpan ℝ := by
  unfold rhoU
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num [Complex.ofReal_div]]
  exact (Q.C.rootSystem.rootSpan ℝ).smul_mem (1 / 2 : ℝ)
    (Submodule.sum_mem _ (fun α _ ↦ Submodule.subset_span ⟨α,rfl⟩))

theorem real_of_character_eq (lam : Dual ℂ Q.C.h) (Λ : Q.C.DominantRealParameter)
    (h : Q.C.centralCharacter lam = Λ.centralCharacter) :
    lam ∈ Q.C.rootSystem.rootSpan ℝ := by
  obtain ⟨w,hw⟩ := (Q.C.centralCharacter_eq_iff lam Λ.val.val).mp h
  rw [hw]
  exact BottomLayerCartan.weyl_weight_in_rootSpan (Q := Q) _ _ Λ.val.property

theorem shifted_weight_real (lam : Dual ℂ Q.C.h) (Λ : Q.C.DominantRealParameter)
    (h : Q.C.centralCharacter lam = Λ.centralCharacter) (t : ℝ) :
    lam + (t : ℂ) • Q.rhoU ∈ Q.C.rootSystem.rootSpan ℝ := by
  exact Submodule.add_mem _ (Q.real_of_character_eq lam Λ h)
    (Submodule.smul_mem _ t Q.rhoU_mem_real)

variable {D : CompactWeightData P} (C : BottomLayerCartan D Q)

variable [P.pairCoordinates.Presentation] [Q.ambientPair.Presentation]

theorem theta_of_adjoint (hC : P.StableCartan Q.C) (lam : Dual ℂ Q.C.h)
    (hl : lam ∈ Q.C.rootSystem.rootSpan ℝ)
    (h : ∀ z, Q.C.centralCharacter lam (centralAdjoint z) = conj (Q.C.centralCharacter lam z)) :
    Q.C.centralCharacter (lam.comp C.thetaCartan) = Q.C.centralCharacter lam := by
  obtain ⟨Λ,hΛ⟩ := SectionSix.dominant_character_of_real_weight Q.C ⟨lam,hl⟩
  change Λ.centralCharacter = Q.C.centralCharacter lam at hΛ
  rw [← SectionSix.centralCharacter_cartan_twist C,← hΛ]
  ext z
  have ht := P.compactAdjoint_character Q.C hC Λ (centralAdjoint z)
  rw [centralAdjoint_involutive] at ht
  exact ht.trans (by rw [hΛ]; exact (by simpa using (h (centralAdjoint z)).symm))

end ClassicalFPP.ProperThetaStableParabolic
