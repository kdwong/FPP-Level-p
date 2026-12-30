import ClassicalFPP.SectionFiveQuaternionicOrdinaryLevi
import ClassicalFPP.SectionFiveQuaternionicDefiningPair
import ClassicalFPP.CentralActionEigenspace
import ClassicalFPP.ParabolicInflation

/-! The original defining representations on the ordinary Levi eigenspaces. -/

noncomputable section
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
private local instance : Module.Flat ℂ B := by
  letI : Module.Free ℂ B := Module.Free.of_divisionRing ℂ B
  exact Module.Flat.of_free

/-- The original defining pair representation restricted to the actual ordinary Levi. -/
def quaternionicResidualOrdinaryLeviDefiningModule : Representations M :=
  Representations.inflate (L).incl (quaternionicResidualOrdinaryLeviPair_inclusion s m d)
    (quaternionicResidualOrdinaryLeviPair_adjoint s m d)
    (Representations.restrictCompact (quaternionicLieCentralizerRestrictionPair (s + m) s H)
      (originalQuaternionicDefiningGKModule (s + m) s))

instance quaternionicResidualOrdinaryLeviDefiningModule_finite :
    FiniteDimensional ℂ (quaternionicResidualOrdinaryLeviDefiningModule s m d).V := by
  change FiniteDimensional ℂ
    (((Fin (s + m) ⊕ Fin s) ⊕ (Fin (s + m) ⊕ Fin s)) → ℂ)
  infer_instance

/-- The real split element, as a central element of its actual Levi. -/
def quaternionicResidualOrdinaryLeviSplitElement : L := ⟨H, lie_self H⟩

theorem quaternionicResidualOrdinaryLeviSplitElement_central (x : L) :
    ⁅quaternionicResidualOrdinaryLeviSplitElement s m d, x⁆ = 0 :=
  Subtype.ext x.property

theorem quaternionicResidualOrdinaryLeviSplitElement_fixed :
    (M).adjoint.coact (quaternionicResidualOrdinaryLeviSplitElement s m d) =
      quaternionicResidualOrdinaryLeviSplitElement s m d ⊗ₜ[ℂ] (1 : B) := by
  apply Module.Flat.rTensor_preserves_injective_linearMap (L).incl.toLinearMap Subtype.val_injective
  have he := LinearMap.congr_fun (quaternionicResidualOrdinaryLeviPair_adjoint s m d)
    (quaternionicResidualOrdinaryLeviSplitElement s m d)
  change (L).incl.toLinearMap.rTensor B
      ((M).adjoint.coact (quaternionicResidualOrdinaryLeviSplitElement s m d)) =
    (K).adjoint.coact H at he
  calc
    _ = (K).adjoint.coact H := he
    _ = H ⊗ₜ[ℂ] (1 : B) := quaternionicLieCentralizerAmbientPair_fixes (s + m) s H
    _ = _ := by rw [LinearMap.rTensor_tmul]; rfl

/-- The defining representation on an eigenspace of the original split element,
with both the original Lie action and the full rational compact action. -/
def quaternionicResidualOrdinaryFibreDefiningModule (a : ℝ) : Representations M :=
  (Representations.centralActionEigenspace (quaternionicResidualOrdinaryLeviDefiningModule s m d)
    (quaternionicResidualOrdinaryLeviSplitElement s m d)
    (quaternionicResidualOrdinaryLeviSplitElement_central s m d)
    (quaternionicResidualOrdinaryLeviSplitElement_fixed s m d) (a : ℂ)).asGK

instance quaternionicResidualOrdinaryFibreDefiningModule_finite (a : ℝ) :
    FiniteDimensional ℂ (quaternionicResidualOrdinaryFibreDefiningModule s m d a).V :=
  FiniteDimensional.of_injective
    (Representations.centralActionEigenspace (quaternionicResidualOrdinaryLeviDefiningModule s m d)
      (quaternionicResidualOrdinaryLeviSplitElement s m d)
      (quaternionicResidualOrdinaryLeviSplitElement_central s m d)
      (quaternionicResidualOrdinaryLeviSplitElement_fixed s m d) (a : ℂ)).inclusion
    Subtype.val_injective

end ClassicalFPP.SectionFive
