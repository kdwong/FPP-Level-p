import AlgebraicFPP.Symplectic.NestedRelativeData
import AlgebraicFPP.Symplectic.QuaternionicLevis
import ClassicalFPP.SectionFiveQuaternionicSiegelBottomInput

/-! The fine parabolic is subordinate to the full unitary Siegel parabolic. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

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

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
variable {p q : ℕ} (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
    (i₀ : Fin p ⊕ Fin q)

local notation "R" => quaternionicContentProperParabolic α β hα hβ i₀
local notation "Q" => quaternionicSiegelProperParabolic p q α β hα hβ i₀
local notation "C" => quaternionicContentCompatiblePositiveCartan α β hα hβ

private theorem siegel_root_nonnegative (γ : (C).h.root)
    (hγ : 0 ≤ (γ.val (R).grading).re) : 0 ≤ (γ.val (Q).grading).re :=
  quaternionicPositiveParameter_nonnegative_implies_siegel p q _
    (quaternionicContentCoordinates_pos hα hβ) γ hγ

private theorem siegel_root_zero (γ : (C).h.root)
    (hγ : (γ.val (R).grading).re = 0) : (γ.val (Q).grading).re = 0 := by
  let δ := (C).rootSystem.reflectionPerm γ γ
  have he : (C).rootSystem.root δ = -(C).rootSystem.root γ :=
    (C).rootSystem.root_eq_neg_iff.mpr rfl
  have hn (T : (C).h) : δ.val T = -γ.val T :=
    congrArg (fun w : Module.Dual ℂ (C).h ↦ w T) he
  have hneg := siegel_root_nonnegative α β hα hβ i₀ δ (by
    rw [hn, Complex.neg_re,hγ,neg_zero])
  rw [hn,Complex.neg_re] at hneg
  exact le_antisymm (neg_nonneg.mp hneg) (siegel_root_nonnegative α β hα hβ i₀ γ hγ.ge)

theorem content_le_siegel : (R).q ≤ (Q).q := by
  change (R).q.toSubmodule ≤ (Q).q.toSubmodule
  rw [(R).parabolic_space,(Q).parabolic_space]
  apply sup_le_sup le_rfl
  exact iSup_le fun γ ↦ iSup_le fun hγ ↦
    le_iSup_of_le γ (le_iSup_of_le (siegel_root_nonnegative α β hα hβ i₀ γ hγ) le_rfl)

theorem contentLevi_le_siegelLevi : (R).l ≤ (Q).l := by
  change (R).l.toSubmodule ≤ (Q).l.toSubmodule
  rw [(R).levi_space,(Q).levi_space]
  apply sup_le_sup le_rfl
  exact iSup_le fun γ ↦ iSup_le fun hγ ↦
    le_iSup_of_le γ (le_iSup_of_le (siegel_root_zero α β hα hβ i₀ γ hγ) le_rfl)

/-- The actual normalized induction from the content Levi inside
the Lie algebra of the Siegel Levi. -/
def siegelNestedData : NestedNormalizedParabolicData (R) (Q) :=
  ProperThetaStableParabolic.nestedDataOfCartans (R) (Q)
    (quaternionicContentBottomLayerCartan α β hα hβ i₀) rfl
    (content_le_siegel α β hα hβ i₀) (contentLevi_le_siegelLevi α β hα hβ i₀)

end ClassicalFPP.SectionFive
