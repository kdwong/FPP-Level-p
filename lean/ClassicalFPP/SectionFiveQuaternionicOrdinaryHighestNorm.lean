import ClassicalFPP.SectionFiveQuaternionicHighestRowsAllRanks
import ClassicalFPP.SectionFiveQuaternionicOrdinaryHomNorm

/-! The original norm bound for arbitrary compact highest weights of actual inducing quotients. -/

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
private local instance : (quaternionicResidualOrdinaryLeviPair s m d).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m d

/-- The actual inducing quotient norm bound holds for every original
highest weight, without assuming that the weight is already presented as rows. -/
theorem quaternionicResidualOrdinaryHom_cost_minimum_of_highest
    (δ : CompactType A₀) (lam : Weight s) (ψ : Module.Dual ℂ (D).h)
    (hψ : (D).IsHighestWeight δ ψ)
    (hlam : Antitone lam) (hbound : ∀ i, lam i ≤ 2 * m + 1) :
    letI := c δ
    letI := (Z lam).coaction
    ∀ f : Hom ℂ B (Fin δ.dim → ℂ) (Z lam).V, f ≠ 0 →
      (D).cost (originalQuaternionicRowWeight (s + m) s (0 : Weight (s + m)) lam) ≤ (D).cost ψ := by
  letI := c δ
  letI := (Z lam).coaction
  intro f hf
  let hr := originalQuaternionicCompact_highest_rows_all_ranks (s + m) s δ ψ hψ
  let ξ := hr.choose
  let ζ := hr.choose_spec.choose
  have he := hr.choose_spec.choose_spec.2.2
  have hδ : (D).IsHighestWeight δ (originalQuaternionicRowWeight (s + m) s ξ ζ) :=
    (congrArg ((D).IsHighestWeight δ) he).mp hψ
  have hn := quaternionicResidualOrdinaryHom_cost_minimum s m δ ξ ζ lam hδ hlam hbound f hf
  exact hn.trans_eq (congrArg (D).cost he.symm)

end ClassicalFPP.SectionFive
