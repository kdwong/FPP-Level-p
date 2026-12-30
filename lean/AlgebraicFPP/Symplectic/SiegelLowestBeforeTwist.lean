import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.SiegelClassification
import AlgebraicFPP.Symplectic.SiegelMatchedBlocks
import ClassicalFPP.SectionFiveQuaternionicSiegelShift
import ClassicalFPP.SectionFiveQuaternionicSiegelTwistLowest
import ClassicalFPP.SectionFourReversalTransport
import AlgebraicFPP.Symplectic.RecoverPairIso

/-! Removal of the determinant character from a lowest type on the
quaternionic Siegel Levi. The resulting weight has the prescribed
noncompact shift, including when lowest types have equal norm. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.SectionThree
open ClassicalFPP.SectionFour TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option maxHeartbeats 1550000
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
open CategoryTheory

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal


variable {p q : ℕ} (α : Weight p) (β : Weight q)
    (ha : Antitone α) (hb : Antitone β) (i : Fin p ⊕ Fin q)
local notation "R" => quaternionicContentProperParabolic α β ha hb i
local notation "C₀" => quaternionicContentBottomLayerCartan α β ha hb i
local notation "C" => quaternionicSiegelBottomLayerCartan α β ha hb i
local notation "Q" => quaternionicSiegelProperParabolic p q α β ha hb i
local notation "n" => (p + q + 1 : ℕ)
local notation "χ" => quaternionicSiegelDeterminantCharacter p q (n)
local notation "Y" => quaternionicSiegelUnitaryModule p q α β ha hb i

local notation "N" => siegelNestedData α β ha hb i
local notation "I" => (N).relative.rightInductionFunctor (Q).levi_preservesBracket (N).relative.degree

local notation "δ" => (Q).determinantPairCharacter
local notation "κ" => parabolicCharacterWeight (C) (δ)
local notation "ω" => (@id (C).Weight (originalQuaternionicRowWeight p q α β))

private theorem siegel_row_shift {V : Type} [AddCommGroup V] [Module ℂ V]
    (W : (Fin p ⊕ Fin q → ℂ) ≃ₗ[ℂ] V) (x y z : V)
    (hx : x = W (Sum.elim (fun i ↦ (α i : ℂ)) (fun j ↦ (β j : ℂ))))
    (hy : y = W (Sum.elim (fun _ ↦ (q : ℂ)) (fun _ ↦ (p : ℂ))))
    (hz : z = W (fun _ ↦ ((p + q + 1 : ℕ) : ℂ))) :
    x - y + z = W (Sum.elim (fun j ↦ ((quaternionicUnitaryWeight α β).top j : ℂ))
      (fun j ↦ ((quaternionicUnitaryWeight α β).bottom j : ℂ))) := by
  rw [hx, hy, hz, ← map_sub, ← map_add]
  apply congrArg W
  funext j
  cases j <;> simp only [Pi.add_apply, Pi.sub_apply, Sum.elim_inl, Sum.elim_inr,
    quaternionicUnitaryWeight, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one,
    Nat.cast_add, Nat.cast_one] <;> ring

theorem siegel_shift_before_twist :
    ((ω) - (C).noncompactShift) + (κ) =
      quaternionicUnitaryCoordinateWeight p q (quaternionicUnitaryWeight α β) :=
  siegel_row_shift α β (originalQuaternionicCoordinateWeight p q) (ω) (C).noncompactShift (κ)
    (originalQuaternionicCoordinateWeight_factors p q _ _).symm
    (quaternionicSiegel_noncompactShift p q α β ha hb i (C))
    (quaternionicSiegel_determinantWeight p q α β ha hb i (C))

/-- The lowest type on the twisted unitary representation determines a
lowest type of the untwisted inducing module on the original Levi. -/
theorem siegel_lowest_before_twist {Z T : Representations.{0} (Q).leviPair}
    (hZ : Z.IsIrreducible)
    (e : (Y) T ≅ pairCharacterTwist (χ) ((Y) Z))
    (h : ∃ τ, (C).IsLeviLowest T τ
      (quaternionicUnitaryCoordinateWeight p q (quaternionicUnitaryWeight α β))) :
    ∃ σ, (C).IsLeviLowest Z σ ((ω) - (C).noncompactShift) := by
  obtain ⟨τ,hτ⟩ := h
  have f : T ≅ pairCharacterTwist (δ) Z :=
    (siegel_identifies α β ha hb i).recoverIso (compactUnitaryFactor_pointsSeparate p q)
      (X := T) («Y» := pairCharacterTwist (δ) Z)
      (e ≪≫ (quaternionicSiegel_determinant_twist_iso p q α β ha hb i Z).symm)
  let σ := characterTwistLeviType (δ).value⁻¹ τ
  refine ⟨σ,(quaternionicSiegel_twist_lowest_iff α β ha hb i Z hZ σ _).mp ?_⟩
  rw [siegel_shift_before_twist α β ha hb i,
    show characterTwistLeviType (δ).value σ = τ from characterTwistLeviType_cancel _ τ]
  exact (leviLowest_pairIso_iff (C) f τ _).mp hτ

end ClassicalFPP.SectionFive
