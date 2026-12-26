import ClassicalFPP.SectionFiveQuaternionicOrdinaryRelativeData
import ClassicalFPP.CartanOrdinaryNormalization

/-! Ordinary half-density for the actual residual quaternionic parabolic. -/

noncomputable section
open Complex LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

variable (s m : ℕ) (d : Fin s → ℝ)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "G" => ℂ ⊗[ℝ] g₀
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s
local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d
local notation "u" => quaternionicResidualOrdinaryRadical s m d
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "K" => quaternionicLieCentralizerAmbientPair (s + m) s H
local notation "M" => quaternionicResidualOrdinaryLeviPair s m d
local notation "r" => quaternionicLieCentralizerRestrictionPair (s + m) s H
local notation "N" => quaternionicResidualOrdinaryRelativeData s m d

private local instance : IsKilling ℝ g₀ := quaternionicSymplecticRealLie_isKilling ε
  (signaturePlaneSign_square (Fin (s + m)) (Fin s))
private local instance : IsKilling ℂ G := isKilling_complexification
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance

/-- The positive ordinary radical is defined over the original quaternionic real form. -/
theorem quaternionicResidualOrdinaryRadical_conjugation (v : G) (hv : v ∈ u) :
    complexificationConjugation g₀ v ∈ u := by
  let c := complexificationConjugation g₀
  have hH : c H = H := by simp only [c, complexificationConjugation_tmul, map_one]
  let W : Submodule ℂ G :=
    { carrier := {v | c v ∈ (u).toSubmodule}
      zero_mem' := by simp
      add_mem' := by
        intro v w hv hw
        change c (v + w) ∈ (u).toSubmodule
        rw [map_add]
        exact add_mem hv hw
      smul_mem' := by
        intro a v hv
        change c (a • v) ∈ (u).toSubmodule
        rw [complexificationConjugation_smul]
        exact Submodule.smul_mem (u).toSubmodule _ hv }
  have hle : (u).toSubmodule ≤ W := by
    rw [quaternionicResidualOrdinaryRadical_eigenspaces]
    refine iSup_le fun a ↦ iSup_le fun ha v hv ↦ ?_
    change c v ∈ (u).toSubmodule
    have he : ⁅H, v⁆ = (a : ℂ) • v := Module.End.mem_eigenspace_iff.mp hv
    have hc : ⁅H, c v⁆ = (a : ℂ) • c v := by
      calc
        ⁅H, c v⁆ = ⁅c H, c v⁆ := by rw [hH]
        _ = c ⁅H, v⁆ := (c.map_lie H v).symm
        _ = (a : ℂ) • c v := by
          rw [he, complexificationConjugation_smul, Complex.conj_ofReal]
    rw [quaternionicResidualOrdinaryRadical_eigenspaces]
    exact Submodule.mem_iSup_of_mem a
      (Submodule.mem_iSup_of_mem ha (Module.End.mem_eigenspace_iff.mpr hc))
  exact hle hv

/-- The actual ordinary half-density follows from the existing compact trace theorem. -/
def quaternionicResidualOrdinaryNormalizedData :
    OrdinaryInduction.NormalizedData (P).pairCoordinates M := by
  apply (P).ordinaryNormalizedDataOfRealRadical M N
  intro v hv
  rw [quaternionicResidualOrdinaryRelativeData_radical_range] at hv ⊢
  exact quaternionicResidualOrdinaryRadical_conjugation s m d v hv

end ClassicalFPP.SectionFive
