import AlgebraicFPP.Symplectic.QuaternionicLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFiveQuaternionicLambdaAProjection
import ClassicalFPP.SectionFiveHighestDominance
import ClassicalFPP.ProductRationalHighestWeights
import ClassicalFPP.BottomLayerApplications

/-! The actual original lowest-type datum for the quaternionic content parabolic. -/

noncomputable section
open Langlands.HarishChandra

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Module LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP

attribute [local instance] LieRing.ofAssociativeRing

universe u

/-- A finite-dimensional rational compact highest weight has nonnegative
integral values on every positive canonical coroot. -/
theorem compactHighestWeight_coroot_nat
    {A₀ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
    [LieAlgebra.IsSemisimple ℝ g₀] (P : CartanPair A₀ g₀) [ρP : P.pairCoordinates.Presentation] [IsKilling ℂ P.k]
    (D : CompactWeightData P) (δ : CompactType A₀) (μ : Module.Dual ℂ D.h)
    (hδ : D.IsHighestWeight δ μ) (γ : D.h.root)
    (hγ : 0 < (γ.val D.positiveElement).re) :
    ∃ n : ℕ, μ (IsKilling.coroot γ.val) = (n : ℂ) := by
  let ρ := compactRationalLieAction P δ.action
  letI : LieRingModule P.k (Fin δ.dim → ℂ) := LieRingModule.compLieHom _ ρ
  letI : LieModule ℂ P.k (Fin δ.dim → ℂ) := LieModule.compLieHom _ ρ
  obtain ⟨v, hv, hw, hpos⟩ := (isHighestWeight_iff_compactRationalLieAction D δ μ).mp hδ
  have hvect : IsHighestWeightVector D.h (positiveRootSubalgebra D.h D.positiveElement) μ v := by
    refine ⟨hv, (LieModule.mem_weightSpace _ _).mpr ?_, ?_⟩
    · exact hw
    · intro Y hY
      exact hpos ⟨Y, hY⟩
  exact SectionFive.highest_weight_coroot_nat D.h D.positiveElement μ v hvect γ hγ

end ClassicalFPP

namespace ClassicalFPP.SectionFive

variable {p q : ℕ}
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "P" => originalQuaternionicSymplecticCartanPair p q
local notation "D" => originalQuaternionicCompactWeightData p q
local notation "T" => originalQuaternionicCompactCartan p q

private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification
private local instance : IsKilling ℂ (P).k := originalQuaternionicCompact_isKilling p q

/-- The original row weight is real on every imaginary compact-real Cartan element. -/
theorem originalQuaternionicRowWeight_real (α : Weight p) (β : Weight q)
    (Z : T) (Y : (P).kReal)
    (hZ : (((Z : T).val : (P).k) : ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) =
      Complex.I ⊗ₜ[ℝ] (Y : quaternionicSymplecticRealLie ε)) :
    (originalQuaternionicRowWeight p q α β Z).im = 0 := by
  let a : Fin p ⊕ Fin q → ℝ := Sum.elim (fun i ↦ (α i : ℝ)) (fun j ↦ (β j : ℝ))
  have he : originalQuaternionicCoordinateWeight p q (fun i ↦ (a i : ℂ)) =
      originalQuaternionicRowWeight p q α β := by
    have hf := originalQuaternionicCoordinateWeight_factors p q
      (fun i ↦ (α i : ℂ)) (fun j ↦ (β j : ℂ))
    apply Eq.trans ?_ hf
    apply congrArg (originalQuaternionicCoordinateWeight p q)
    funext i
    cases i <;> simp [a]
  exact (congrArg (fun μ : Module.Dual ℂ T ↦ (μ Z).im) he) ▸
    originalQuaternionicCoordinateWeight_real p q a Z Y hZ

/-- A finite-dimensional original compact highest weight is dominant for
the actual canonical compact coroots. -/
theorem quaternionicContentBottomCartan_compactDominant
    (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
    (i₀ : Fin p ⊕ Fin q)
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra p q))
    (hδ : (D).IsHighestWeight δ (originalQuaternionicRowWeight p q α β)) :
    (quaternionicContentBottomLayerCartan α β hα hβ i₀).compactDominant
      (originalQuaternionicRowWeight p q α β) := by
  refine ⟨originalQuaternionicRowWeight_real α β, ?_⟩
  intro γ hγ
  obtain ⟨n, hn⟩ := compactHighestWeight_coroot_nat P D δ
    (originalQuaternionicRowWeight p q α β) hδ γ hγ
  change 0 ≤ (originalQuaternionicRowWeight p q α β (IsKilling.coroot γ.val)).re
  exact (congrArg Complex.re hn).symm ▸ (by simp : 0 ≤ ((n : ℂ)).re)

/-- The original irreducible representation and its specified lowest
compact type supply all hypotheses of the lowest-type correspondence. -/
def quaternionicContentBottomLayerInput
    (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
    (i₀ : Fin p ⊕ Fin q)
    (X : HC.{0} (quaternionicSymplecticPresentation p q).pair)
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra p q))
    (hX : (ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X).IsIrreducible) (hlow : (D).IsLowest (ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X).coaction δ)
    (hδ : (D).IsHighestWeight δ (originalQuaternionicRowWeight p q α β)) :
    ABPTV.BottomLayerInput (quaternionicContentBottomLayerCartan α β hα hβ i₀) X where
  lowestType := δ
  weight := originalQuaternionicRowWeight p q α β
  lambdaA := originalQuaternionicContentWeight p q α β
  irreducible := hX
  lowest := hlow
  highest := hδ
  dominant := quaternionicContentBottomCartan_compactDominant α β hα hβ i₀ δ hδ
  projection := quaternionicContentBottomCartan_isLambdaA α β hα hβ i₀
  contains := quaternionicContentBottomCartan_contains α β hα hβ i₀

end ClassicalFPP.SectionFive
