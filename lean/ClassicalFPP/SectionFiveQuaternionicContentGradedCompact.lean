import ClassicalFPP.SectionFiveQuaternionicContentCompactLeviPair
import ClassicalFPP.ProductAdjointAction
import ClassicalFPP.RationalComoduleExact
import TauCeti.Algebra.Coalgebra.Subcomodule.Induced
import TauCeti.Algebra.Coalgebra.Subcomodule.Lattice

/-! The compact content centralizer preserves the grading eigenspaces. -/

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

open LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule TauCeti.Comodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {p q : ℕ}
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "G" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "P" => originalQuaternionicSymplecticCartanPair p q

private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ G := isKilling_complexification

variable (α : Weight p) (β : Weight q)
local notation "B" => quaternionicContentCompactLeviCoordinateAlgebra α β
local notation "PLevi" => quaternionicContentCompactLeviAmbientPair α β
local notation "H" => quaternionicContentGrading α β

private local instance : CommRing B := inferInstance
private local instance : HopfAlgebra ℂ B := inferInstance

local notation "d" => (PLevi).adjoint.coact

theorem quaternionicContentCompactLeviAdjoint_bracket (x y : G) :
    d ⁅x, y⁆ =
      (TensorProduct.lift (LieAlgebra.ad ℂ G).toLinearMap).rTensor B
        (tensorCombine (d x ⊗ₜ[ℂ] d y)) := by
  exact corestrict_preserves_bracket (P).adjoint (P).preservesBracket
    (quaternionicContentCompactLeviRestriction α β).hom x y

abbrev quaternionicContentCompactGradingAction : Module.End ℂ G :=
  LieAlgebra.ad ℂ G H

theorem quaternionicContentCompactLevi_gradingAction (x : G) :
    d (quaternionicContentCompactGradingAction α β x) =
      (quaternionicContentCompactGradingAction α β).rTensor B (d x) := by
  change d ⁅H, x⁆ = _
  rw [quaternionicContentCompactLeviAdjoint_bracket,
    quaternionicContentCompactLeviAmbientPair_fixes_grading]
  generalize d x = w
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul y b =>
    simp only [tensorCombine_tmul_tmul, one_mul, LinearMap.rTensor_tmul]
    rfl
  | add y z hy hz => simp only [TensorProduct.tmul_add, map_add, hy, hz]

def quaternionicContentCompactGradingEigenspace (z : ℂ) :
    letI := (PLevi).adjoint
    TauCeti.Subcomodule ℂ B G := by
  letI := (PLevi).adjoint
  let f : Hom ℂ B G G :=
    ⟨quaternionicContentCompactGradingAction α β - z • LinearMap.id, by
      apply LinearMap.ext
      intro x
      let T : Module.End ℂ G := quaternionicContentCompactGradingAction α β -
        z • LinearMap.id
      change T.rTensor B (d x) = d (T x)
      dsimp only [T]
      rw [LinearMap.rTensor_sub, LinearMap.rTensor_smul, LinearMap.rTensor_id]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        map_sub, map_smul]
      exact congrArg (fun w : G ⊗[ℂ] B ↦ w - z • d x)
        (quaternionicContentCompactLevi_gradingAction α β x).symm⟩
  exact RationalComodule.kernel f

theorem quaternionicContentCompactGradingEigenspace_toSubmodule (z : ℂ) :
    letI := (PLevi).adjoint
    (quaternionicContentCompactGradingEigenspace α β z).toSubmodule =
      (quaternionicContentCompactGradingAction α β).eigenspace z := by
  letI := (PLevi).adjoint
  change LinearMap.ker (quaternionicContentCompactGradingAction α β -
    z • LinearMap.id) = _
  ext x
  rw [LinearMap.mem_ker, Module.End.mem_eigenspace_iff]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]

abbrev quaternionicContentGradingPart (S : Set ℂ) : Submodule ℂ G :=
  ⨆ z ∈ S, (quaternionicContentCompactGradingAction α β).eigenspace z

def quaternionicContentCompactGradingPart (S : Set ℂ) :
    letI := (PLevi).adjoint
    TauCeti.Subcomodule ℂ B G :=
  letI := (PLevi).adjoint
  ⨆ z ∈ S, quaternionicContentCompactGradingEigenspace α β z

theorem quaternionicContentCompactGradingPart_toSubmodule (S : Set ℂ) :
    letI := (PLevi).adjoint
    (quaternionicContentCompactGradingPart α β S).toSubmodule =
      quaternionicContentGradingPart α β S := by
  letI := (PLevi).adjoint
  change (⨆ z ∈ S, quaternionicContentCompactGradingEigenspace α β z).toSubmodule = _
  simp only [TauCeti.Subcomodule.iSup_toSubmodule]
  change (⨆ z ∈ S, (quaternionicContentCompactGradingEigenspace α β z).toSubmodule) =
    ⨆ z ∈ S, (quaternionicContentCompactGradingAction α β).eigenspace z
  apply iSup_congr
  intro z
  apply iSup_congr
  intro hz
  exact quaternionicContentCompactGradingEigenspace_toSubmodule α β z

end ClassicalFPP.SectionFive
