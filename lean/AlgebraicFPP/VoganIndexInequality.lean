import SharedGK.Modules.Basic
import AlgebraicFPP.VoganFactorTransfer
import AlgebraicFPP.SphericalFixedPositivity

noncomputable section
open scoped Classical TensorProduct
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 650000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV SectionNine

variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) l} {R : P.Presentation}

namespace SectionNine
open Descent RationalComodule SectionTen WithConv CompactMultiplicity
open SectionFour SectionFive ActiveBlock CompactInduction
attribute [local instance 100] LieRing.ofAssociativeRing

variable {Γ : PairConjugation P}

/-- On a residual factor the sign follows from the real or quaternionic
spherical calculation at the actual infinitesimal character. On a complex
factor the cited adjoint sign gives a one-dimensional negative subspace
in the multiplicity space. -/
theorem VoganFactorTransfer.comparison {X : HC.{0} R.pair}
    {B : (inCoordinates (P := P) R X).InvariantHermitianForm Γ}
    {θ : CompactType A} {F : Factor}
    (h : VoganFactorTransfer R X B θ F) : IndexComparison R X B θ F := by
  cases h with
  | @mk A' l' _ _ _ _ _ _ P' Γ' R' K hΓ J τ H hJ hH hs hdata hv =>
    have hfix : ∃ v : J.obj.V, v ≠ 0 ∧ ∀ k, J.obj.compactAction k v = v := by
      obtain ⟨v,hv',hpos⟩ := hs
      refine ⟨v,?_,hv'⟩
      rintro rfl
      simp at hpos
    cases hk : F.kind with
    | real =>
      rw [hk] at hdata
      obtain ⟨L,Y,hY,hW,hr,hk',ha,hi,hχ⟩ := hdata
      have hp := spherical_fixed_nonneg L Γ' K hΓ ha orthogonalAdjoint Matrix.trace_transpose
        hk' F.ν Matrix.transpose_transpose hi (real_center (P := P') L hk') hJ hχ H hs
      exact IndexComparison.real_factor (R := R') (τ := τ) Γ' F hk K hΓ
        L Y hY hW hr hk' ha hi hJ hχ hfix H hH hp hv
    | quaternionic =>
      rw [hk] at hdata
      obtain ⟨L,Y,hY,hW,hr,hk',ha,hi,hχ⟩ := hdata
      have hp := spherical_fixed_nonneg L Γ' K hΓ ha symplecticAdjoint symplecticAdjoint_trace
        hk' F.ν symplecticAdjoint_involutive hi (quaternionic_center (P := P') L hk') hJ hχ H hs
      exact IndexComparison.quaternionic_factor (R := R') (τ := τ) Γ' F hk K hΓ
        L Y hY hW hr hk' ha hi hJ hχ hfix H hH hp hv
    | complex a =>
      rw [hk] at hdata
      exact IndexComparison.of_complex_vector (R := R') K F hk hΓ H τ hJ hH hs hdata hv

end SectionNine
end ClassicalFPP
