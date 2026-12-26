import ClassicalFPP.SectionFiveQuaternionicOrdinaryHighestNorm
import ClassicalFPP.SectionFiveQuaternionicOrdinaryOccurrence
import ClassicalFPP.SectionFiveQuaternionicOrdinaryMultiplicityOne

/-! Lowestness and multiplicity one in the actual normalized ordinary standard module. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
attribute [local irreducible] quaternionicResidualOrdinaryStandardModule
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi
variable (s m : ℕ)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s
local notation "D" => originalQuaternionicCompactWeightData (s + m) s
local notation "A₀" => quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "d" => quaternionicResidualRegularParameters s
local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "r" => (quaternionicLieCentralizerRestriction (s + m) s H).hom
local notation "Z" lam => quaternionicResidualOrdinarySymmetricCoefficient s m lam
local notation "c" δ => corestrictRationalComodule (r).toCoalgHom (δ).action
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) := isKilling_complexification
private local instance : IsKilling ℂ (P).k := originalQuaternionicCompact_isKilling (s + m) s
private local instance : AddCommGroup (P).k := inferInstance
private local instance : Module ℂ (P).k := inferInstance
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance

/-- The original type (0,lambda) is lowest in the actual normalized
ordinary standard module, for every real continuous parameter and every rank. -/
theorem quaternionicResidualOrdinaryStandardModule_isLowest
    (δ : CompactType A₀) (lam : Weight s) (x : Fin s → ℝ)
    (hδ : (D).IsHighestWeight δ (originalQuaternionicRowWeight (s + m) s (0 : Weight (s + m)) lam))
    (hlam : Antitone lam) (hbound : ∀ i, lam i ≤ 2 * m + 1) :
    let S := quaternionicResidualOrdinaryStandardModule s m lam x
    (D).IsLowest S.coaction δ := by
  intro S
  have hocc := (quaternionicResidualOrdinaryStandardModule_occurs_iff s m δ lam x).mpr
    (quaternionicResidualOrdinaryHom_nonzero s m δ lam hδ)
  refine ⟨hocc, originalQuaternionicRowWeight (s + m) s (0 : Weight (s + m)) lam, hδ, ?_⟩
  intro σ ν hσ hν
  have hex := (quaternionicResidualOrdinaryStandardModule_occurs_iff s m σ lam x).mp hσ
  exact quaternionicResidualOrdinaryHom_cost_minimum_of_highest s m σ lam ν hν hlam hbound
    hex.choose hex.choose_spec

/-- The compact conclusions of Proposition 5.2 for the actual normalized
ordinary standard module: the prescribed original type is lowest and occurs once. -/
theorem quaternionicResidualOrdinaryStandardModule_lowest_multiplicity_one
    (δ : CompactType A₀) (lam : Weight s) (x : Fin s → ℝ)
    (hδ : (D).IsHighestWeight δ (originalQuaternionicRowWeight (s + m) s (0 : Weight (s + m)) lam))
    (hlam : Antitone lam) (hbound : ∀ i, lam i ≤ 2 * m + 1) :
    letI := δ.action
    let S := quaternionicResidualOrdinaryStandardModule s m lam x
    letI := S.coaction
    (D).IsLowest S.coaction δ ∧
      Module.finrank ℂ (Hom ℂ (ℂ ⊗[ℝ] A₀) (Fin δ.dim → ℂ) S.V) = 1 := by
  letI := δ.action
  let S := quaternionicResidualOrdinaryStandardModule s m lam x
  letI := S.coaction
  exact ⟨quaternionicResidualOrdinaryStandardModule_isLowest s m δ lam x hδ hlam hbound,
    quaternionicResidualOrdinaryStandardModule_multiplicity_one s m δ lam x hδ⟩

end ClassicalFPP.SectionFive
