import ClassicalFPP.SectionFiveQuaternionicOrdinaryHomMultiplicity
import ClassicalFPP.SectionFiveQuaternionicOrdinaryStandardModule

/-! The branching bound in actual normalized induction, by the existing Section 4 reciprocity theorem. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix TauCeti.Comodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
variable (s m : ℕ)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s
local notation "D" => originalQuaternionicCompactWeightData (s + m) s
local notation "A" => quaternionicCompactProductCoordinateAlgebra (s + m) s
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) := isKilling_complexification
private local instance : IsKilling ℂ (P).k := originalQuaternionicCompact_isKilling (s + m) s
private local instance : AddCommGroup (P).k := inferInstance
private local instance : Module ℂ (P).k := inferInstance

/-- In every rank and for every real continuous parameter, the original
compact type of highest weight $(0^{s+m}\mid\lambda)$ occurs at most once
in the actual normalized standard module. -/
theorem quaternionicResidualOrdinaryStandardModule_multiplicity_le_one
    (δ : CompactType A) (lam : Weight s) (x : Fin s → ℝ)
    (hδ : (D).IsHighestWeight δ (originalQuaternionicRowWeight (s + m) s (fun _ ↦ 0) lam)) :
    letI := δ.action
    let S := quaternionicResidualOrdinaryStandardModule s m lam x
    letI := S.coaction
    Module.finrank ℂ (Hom ℂ (ℂ ⊗[ℝ] A) (Fin δ.dim → ℂ) S.V) ≤ 1 := by
  letI := δ.action
  let S := quaternionicResidualOrdinaryStandardModule s m lam x
  letI := S.coaction
  exact (quaternionicResidualOrdinaryStandardModule_finrank s m lam x δ.action).trans_le
    (quaternionicResidualOrdinaryHom_finrank_le_one s m δ lam hδ)

end ClassicalFPP.SectionFive
