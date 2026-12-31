import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneStringsLowest
import AlgebraicFPP.PlanePrefixNorm
import AlgebraicFPP.PlaneInitialGenuine
import AlgebraicFPP.CompactKernelScalars

/-! The value of a full rotation on a minimal spin type. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

namespace ClassicalFPP.SectionSeven
open SectionSix
open SectionFive (prefixSum)

open RationalComodule TauCeti.Comodule WithConv
variable {r b : ℕ} {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} [P.pairCoordinates.Presentation] {D : CompactWeightData P}
  {B₀ : Type} [CommRing B₀] [HopfAlgebra ℂ B₀]
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {Q : ProperThetaStableParabolic P B₀} [Q.ambientPair.Presentation]
  (C : BottomLayerCartan D Q) (hr : r ≤ b) (E : Basis (Fin r ⊕ Fin b) ℂ D.h)
  {μ σ : CompactType A} {χ ψ : Dual ℂ D.h} {a p : Fin r → ℕ} {q : Fin b → ℕ}


variable (R : SpinTorus D E)
omit [P.pairCoordinates.Presentation] [Q.ambientPair.Presentation] in
include C in
theorem central_spin_scalar (hz : ∀ Y, atPoint R.z P.adjoint Y = Y) :
    ∃ s : ℂ, ∀ v, atPoint R.z σ.action v = s • v := by
  let _ : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) :=
    Module.Finite.of_injective P.inclusion.toLinearMap P.injective_inclusion
  let k := toConv R.z
  have he (t) : conjugateTangent k t = t := by
    apply P.injective_inclusion
    exact (P.pairCoordinates.inclusion_conjugateTangent P.preservesBracket P.adjoint_differential
      (LieAlgebra.center_eq_bot (R := ℂ) (L := ℂ ⊗[ℝ] g)) k t).symm.trans (hz (P.inclusion t))
  exact scalar_of_conjugate_eq C.ambientPoints C.ambientConnected k he σ.action σ.simple

omit [Q.ambientPair.Presentation] in
include C in
theorem central_half_type (hz : ∀ Y, atPoint R.z P.adjoint Y = Y)
    (hw : D.IsHighestWeight μ χ)
    (hi : ∀ i, |(E.dualBasis.repr χ i).re| = 1/2) (i : Fin r ⊕ Fin b) :
    ∀ v, atPoint R.z μ.action v = -v := by
  obtain ⟨v,hv,hw,_⟩ := hw
  obtain ⟨m,hm,he⟩ := R.on_weight μ.action hv (fun j ↦ χ (E j)) (fun j ↦ hw (E j))
  have ho : Odd (m i) := by
    have hi' := hi i
    rw [Basis.dualBasis_repr] at hi'
    have hx := congrArg Complex.re (hm i)
    norm_num at hx
    rcases eq_or_eq_neg_of_abs_eq (hi'.trans (abs_of_pos (by norm_num : 0 < (1:ℝ)/2)).symm)
      with ha|ha
    · have : (m i:ℝ) = 1 := by linarith
      have he : m i = 1 := by exact_mod_cast this
      rw [he]
      exact odd_one
    · have : (m i:ℝ) = -1 := by linarith
      have he : m i = -1 := by exact_mod_cast this
      rw [he]
      exact odd_one.neg
  obtain ⟨s,hs⟩ := central_spin_scalar C E R (σ := μ) hz
  have hv' := he i
  rw [hs,ho.neg_one_zpow] at hv'
  have hs' := smul_left_injective ℂ hv hv'
  intro v
  rw [hs,hs',neg_one_smul]

#print axioms central_half_type
end ClassicalFPP.SectionSeven
