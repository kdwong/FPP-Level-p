import AlgebraicFPP.RealMatching

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeBD
open Rows TypeC
variable {n : ℕ} {a b : Fin n → ℝ} {μ : Fin n → ℕ} {i j : Fin n}
variable {odd : Bool} {v r : Fin n → ℝ} {m : ℕ}
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g₀
attribute [local instance 100] LieRing.ofAssociativeRing
open Matrix
local notation "J" => Fin odd.toNat ⊕ Fin n ⊕ Fin n
namespace Matrices
variable (C : Matrices D n odd)

variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
local notation "θ" => complexificationLieEquiv P.theta

variable {N : ℕ} {μ : Fin N → ℕ} {u : Fin (N - column μ 2) → ℝ}
variable (hD : D.HasKillingNorm) (hn : 2 ≤ n ∨ odd = true)
  (hN : N = 2*n + odd.toNat) (hm : Rows.Admissible N μ)

/-- The angular grading fixes the residual block and the equal-degree
blocks. The spectrum is specified on coroots, hence up to translation. -/
def HasSpectrum (u : Fin (N - column μ 2) → ℝ)
    (ξ : Module.Dual ℂ C.fullCartan.h) : Prop :=
  ∃ σ : Equiv.Perm (Fin odd.toNat ⊕ Fin n ⊕ Fin n),
    (∀ i, planeEntries (angularRow (planeRow hN μ)) (σ i) =
      planeEntries (odd := odd) (angularRow (planeRow hN μ)) i) ∧
    C.fullCoordinates.IsDiagonalParameter ξ (realSpectrum hN hm u ∘ σ.symm)

include hD hn in
theorem angular_at_spectrum {ξ : Module.Dual ℂ C.fullCartan.h}
    (hu : SymmetricExponents (realDegrees μ) u) (hv : C.HasSpectrum hN hm u ξ) :
    ∃ F : Angular P C.fullCartan (realLists hN hm hu).data,
      F.H₀ = C.grading (planeRow hN μ) ∧ F.parameter = ξ := by
  obtain ⟨σ,hg,hv⟩ := hv
  have hd := real_distinct (realLists hN hm hu)
  refine ⟨(C.angular hD hn hN hm hu).reorderGrade hd hg,rfl,
    (C.angular hD hn hN hm hu).reorderGrade_parameter hd hg ξ ?_⟩
  intro α i j hij hα
  have h := hv α (σ i) (σ j) (σ.injective.ne hij) hα
  simp only [Function.comp_apply, Equiv.symm_apply_apply] at h
  exact h

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
