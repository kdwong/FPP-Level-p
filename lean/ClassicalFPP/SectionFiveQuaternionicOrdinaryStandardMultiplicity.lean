import ClassicalFPP.SectionFiveQuaternionicOrdinaryRestriction
import AlgebraicFPP.Symplectic.RestrictedMultiplicityLaw
import AlgebraicFPP.Symplectic.OrdinaryCompactHomBound
import AlgebraicFPP.Symplectic.QuaternionicCompactMultiplicities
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
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "d" => quaternionicResidualRegularParameters s
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "M" => quaternionicResidualOrdinaryLeviPair s m d
local notation "N" => quaternionicResidualOrdinaryNormalizedData s m d

private local instance : IsKilling ℝ g₀ := quaternionicSymplecticRealLie_isKilling ε
  (signaturePlaneSign_square (Fin (s + m)) (Fin s))
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] g₀) := isKilling_complexification
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : (M).Presentation := quaternionicResidualOrdinaryLeviPresentation s m d

private local instance : IsKilling ℂ (P).k := originalQuaternionicCompact_isKilling (s + m) s
private local instance : AddCommGroup (P).k := inferInstance
private local instance : Module ℂ (P).k := inferInstance

attribute [local irreducible] quaternionicResidualOrdinaryNormalizedData
attribute [local irreducible] quaternionicResidualOrdinarySymmetricCoefficient

local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d
local notation "r" => (quaternionicLieCentralizerRestriction (s + m) s H).hom

abbrev quaternionicResidualMultiplicityLaw :=
  (P).multiplicity_law (M) (N) (r)
    (quaternionicResidualOrdinaryNormalizedData_compact_coordinate s m d)
    (T := CompactType A) (I := Weight s) (J := Fin s → ℝ)
    (fun δ ↦ δ.dim) (fun δ ↦ δ.action)
    (fun δ lam ↦ (D).IsHighestWeight δ
      (originalQuaternionicRowWeight (s + m) s (fun _ ↦ 0) lam))
    (quaternionicResidualOrdinaryStandardParameters s m)
    (quaternionicResidualOrdinaryStandardParameters_multiplicities s m)
    (quaternionicResidualOrdinarySymmetricCoefficient s m)

/-- The type of weight $(0^{s+m}\mid\lambda)$ occurs at most once at every parameter. -/
abbrev quaternionicResidualOrdinaryStandardModule_multiplicity_le_one :=
  quaternionicResidualMultiplicityLaw s m (fun n ↦ n ≤ 1)
    (quaternionicResidualOrdinaryHom_finrank_le_one s m)

end ClassicalFPP.SectionFive
