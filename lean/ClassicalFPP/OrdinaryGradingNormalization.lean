import ClassicalFPP.OrdinaryGradingRelative
import ClassicalFPP.CartanOrdinaryNormalization

/-! Real ordinary parabolics and the algebraic half-density. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
namespace ClassicalFPP.OrdinaryGrading
open RationalComodule TauCeti.Comodule
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] (P : CartanPair A g)
  (u : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B)
local notation "G" => ℂ ⊗[ℝ] g
local notation "C" => ℂ ⊗[ℝ] A


variable (H : ℂ ⊗[ℝ] g) (hB : AlgebraicPointsSeparate B)
  (hH : (compactPair P u).adjoint.coact H = H ⊗ₜ[ℂ] (1 : B))
local notation "O" => compactPair P u
local notation "q" => nonnegativeAdjointSubalgebra H
local notation "Z" => OrdinaryInduction.SRV.elementCentralizer H
local notation "Q" => parabolicPair P u H hB hH
local notation "M" => leviPair P u H hB hH

variable (hA : (⨆ z : ℂ, (LieAlgebra.ad ℂ (ℂ ⊗[ℝ] g) H).eigenspace z) = ⊤)
  (hreal : ∀ z : ℂ, ∀ x : ℂ ⊗[ℝ] g, x ≠ 0 → ⁅H,x⁆ = z • x → z.im = 0)
local notation "pr" => adjointGradingLeviProjection H hA hreal
local notation "N" => adjointGradingRadical H

include hA hreal in
/-- Complex conjugation preserves every real eigenspace of a real
grading and hence the sum of the positive eigenspaces. -/
theorem real_radical (hr : complexificationConjugation g H = H)
    (X : G) (hx : X ∈ N) : complexificationConjugation g X ∈ N := by
  let c := complexificationConjugation g
  let W : Submodule ℂ (G) :=
    { carrier := {x | c x ∈ (N).toSubmodule}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        change c (x+y) ∈ (N).toSubmodule
        rw [map_add]
        exact add_mem hx hy
      smul_mem' := by
        intro a x hx
        change c (a • x) ∈ (N).toSubmodule
        rw [complexificationConjugation_smul]
        exact Submodule.smul_mem (N).toSubmodule _ hx }
  suffices (N).toSubmodule ≤ W from this hx
  rw [adjointGradingRadical_toSubmodule H hA hreal]
  refine iSup_le fun r ↦ iSup_le fun hr' Y hy ↦ ?_
  change c Y ∈ (N).toSubmodule
  have he : ⁅H,Y⁆ = (r:ℂ) • Y := Module.End.mem_eigenspace_iff.mp hy
  have hc : ⁅H,c Y⁆ = (r:ℂ) • c Y := by
    calc
      ⁅H,c Y⁆ = ⁅c H,c Y⁆ := by rw [show c H = H from hr]
      _ = c ⁅H,Y⁆ := (c.map_lie H Y).symm
      _ = (r:ℂ) • c Y := by
        rw [he,complexificationConjugation_smul,Complex.conj_ofReal]
  rw [adjointGradingRadical_toSubmodule H hA hreal]
  exact Submodule.mem_iSup_of_mem r
    (Submodule.mem_iSup_of_mem hr' (Module.End.mem_eigenspace_iff.mpr hc))


variable [P.pairCoordinates.Presentation] [R : (compactPair P u).Presentation]
  [S : (leviPair P u H hB hH).Presentation]
local notation "D" => relative P u H hB hH hA hreal

/-- Ordinary parabolic induction with the half-trace of the action
on the positive radical and trivial compact half-density. -/
def normalized (hr : complexificationConjugation g H = H) :
    OrdinaryInduction.NormalizedData P.pairCoordinates (M) := by
  apply P.ordinaryNormalizedDataOfRealRadical (M) (D)
  intro X hx
  rw [radical_range P u H hB hH hA hreal] at hx ⊢
  exact real_radical H hA hreal hr X hx

theorem normalized_parabolic (hr : complexificationConjugation g H = H) :
    (normalized P u H hB hH hA hreal hr).parabolicData.parabolic = (q) := rfl

theorem normalized_projection (hr : complexificationConjugation g H = H)
    (X : q) :
    (normalized P u H hB hH hA hreal hr).parabolicData.projection X = (pr) X := rfl

end ClassicalFPP.OrdinaryGrading
