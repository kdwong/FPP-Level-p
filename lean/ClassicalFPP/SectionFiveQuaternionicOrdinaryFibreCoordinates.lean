import ClassicalFPP.SectionFiveQuaternionicOrdinaryDefining
import ClassicalFPP.SectionFiveQuaternionicSplitEigenspace

/-! The two complex coordinates of the actual quaternionic ordinary defining coefficient. -/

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

private theorem central_eigenspace_eq {B g : Type} [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates B g} [P.Presentation]
    (X : Representations.{0} P) (H : g) (hc : ∀ x, ⁅H, x⁆ = 0)
    (hf : P.adjoint.coact H = H ⊗ₜ[ℂ] (1 : B)) (z : ℂ) :
    letI := X.coaction
    (Representations.centralActionEigenspace X H hc hf z).carrier.toSubmodule =
      Module.End.eigenspace (X.action H) z := by
  letI := X.coaction
  apply Submodule.ext
  intro v
  exact (OrdinaryInduction.mem_fixedActionEigenspace X H hf z v).trans
    Module.End.mem_eigenspace_iff.symm

variable (s m : ℕ) (d : Fin s → ℝ)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "G" => ℂ ⊗[ℝ] g₀
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "M" => quaternionicResidualOrdinaryLeviPair s m d
local notation "Idx" => (Fin (s + m) ⊕ Fin s) ⊕ (Fin (s + m) ⊕ Fin s)
local notation "V" => Idx → ℂ
local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d
local notation "Hmat" => (quaternionicResidualSplitElement s m d).val.val
local notation "E" => quaternionicSymplecticComplexification ε
  (signaturePlaneSign_square (Fin (s + m)) (Fin s))
local notation "X" => quaternionicResidualOrdinaryLeviDefiningModule s m d
local notation "T" => quaternionicResidualOrdinaryLeviSplitElement s m d

private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance

/-- The defining split eigenspace underlying the actual rational ordinary coefficient. -/
abbrev quaternionicResidualOrdinaryFibreSpace (a : ℝ) : Submodule ℂ (X).V :=
  letI := (X).coaction
  (Representations.centralActionEigenspace (P := M) (X) T
    (quaternionicResidualOrdinaryLeviSplitElement_central s m d)
    (quaternionicResidualOrdinaryLeviSplitElement_fixed s m d) (a : ℂ)).carrier.toSubmodule

theorem quaternionicResidualOrdinaryFibreSpace_eq (a : ℝ) :
    quaternionicResidualOrdinaryFibreSpace s m d a =
      Module.End.eigenspace (Matrix.toLinAlgEquiv' Hmat) (a : ℂ) := by
  letI := (X).coaction
  have hH : ((E) H).val = Hmat := by
    change (quaternionicSymplecticComplexificationMap ε H).val = _
    rw [quaternionicSymplecticComplexificationMap_tmul, one_smul]
  have hA : (X).action T = Matrix.toLinAlgEquiv' Hmat := by
    change LinearMap.toMatrixAlgEquiv'.symm (((E) H).val) = _
    rw [hH]
    rfl
  exact (central_eigenspace_eq (X) T
    (quaternionicResidualOrdinaryLeviSplitElement_central s m d)
    (quaternionicResidualOrdinaryLeviSplitElement_fixed s m d) (a : ℂ)).trans
      (congrArg (fun f : Module.End ℂ V ↦ Module.End.eigenspace f (a : ℂ)) hA)

/-- The actual pair coefficient has the ordinary matrix eigenspace as its underlying space. -/
def quaternionicResidualOrdinaryFibreEigenspaceEquiv (a : ℝ) :
    (quaternionicResidualOrdinaryFibreDefiningModule s m d a).V ≃ₗ[ℂ]
      Module.End.eigenspace (Matrix.toLinAlgEquiv' Hmat) (a : ℂ) :=
  letI := (X).coaction
  LinearEquiv.ofEq _ _ (quaternionicResidualOrdinaryFibreSpace_eq s m d a)

/-- Each nonzero regular quaternionic line coefficient has exactly two
complex defining coordinates, with no supplied identification. -/
def quaternionicResidualOrdinaryFibreCoordinates (i : Fin s) (hi : d i ≠ 0)
    (hreg : Function.Injective (fun j ↦ d j ^ 2)) :
    (quaternionicResidualOrdinaryFibreDefiningModule s m d (d i)).V ≃ₗ[ℂ] (ℂ × ℂ) :=
  (quaternionicResidualOrdinaryFibreEigenspaceEquiv s m d (d i)).trans
    (quaternionicResidualSplitEigenspaceEquiv s m d i hi hreg).symm

theorem quaternionicResidualOrdinaryFibre_finrank (i : Fin s) (hi : d i ≠ 0)
    (hreg : Function.Injective (fun j ↦ d j ^ 2)) :
    Module.finrank ℂ (quaternionicResidualOrdinaryFibreDefiningModule s m d (d i)).V = 2 := by
  rw [(quaternionicResidualOrdinaryFibreCoordinates s m d i hi hreg).finrank_eq]
  simp

end ClassicalFPP.SectionFive
