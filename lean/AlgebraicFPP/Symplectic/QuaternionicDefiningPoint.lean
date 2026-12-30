import AlgebraicFPP.Symplectic.RestrictedInflationPoint
import ClassicalFPP.SectionFiveQuaternionicOrdinaryDefining
import ClassicalFPP.SectionFourPairCoordinateTransport

/-! The original coaction on the defining space of the ordinary Levi. -/

noncomputable section
open ClassicalFPP.RationalComodule
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

variable (s m : ℕ) (d : Fin s → ℝ)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "G" => ℂ ⊗[ℝ] g₀
local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d
local notation "L" => quaternionicResidualOrdinaryLevi s m d
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "K" => quaternionicLieCentralizerAmbientPair (s + m) s H
local notation "M" => quaternionicResidualOrdinaryLeviPair s m d

private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance

private theorem quaternionic_defining_coaction (a b : ℕ) :
    (originalQuaternionicDefiningGKModule a b).coaction = quaternionicCompactProductDefining a b := by
  unfold originalQuaternionicDefiningGKModule
  exact Representations.coaction_ofCoefficients _ _ _ _

theorem quaternionicResidualOrdinaryLeviDefining_atPoint (k : B →ₐ[ℂ] ℂ)
    (v : ((Fin (s + m) ⊕ Fin s) ⊕ (Fin (s + m) ⊕ Fin s)) → ℂ) :
    atPoint k (quaternionicResidualOrdinaryLeviDefiningModule s m d).coaction v =
      atPoint (k.comp (quaternionicLieCentralizerRestriction (s + m) s H).hom.toAlgHom)
        (quaternionicCompactProductDefining (s + m) s) v :=
  Representations.inflate_restrictCompact_atPoint
    (quaternionicLieCentralizerRestrictionPair (s + m) s H) (T := M)
    (L).incl (quaternionicResidualOrdinaryLeviPair_inclusion s m d)
    (quaternionicResidualOrdinaryLeviPair_adjoint s m d)
    (originalQuaternionicDefiningGKModule (s + m) s) _
    (quaternionic_defining_coaction (s + m) s) k v

end ClassicalFPP.SectionFive
