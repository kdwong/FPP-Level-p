import AlgebraicFPP.QuaternionicMatching

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeC
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g₀
open ClassicalFPP.SectionSeven ClassicalFPP.SectionEight Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ}
local notation "J" => Fin n ⊕ Fin n

namespace Matrices
variable (C : Matrices D n)

variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
local notation "θ" => complexificationLieEquiv P.theta

/-- The quaternionic spectrum on the full Cartan, allowing reorderings
inside the eigenspaces of the angular grading. A common additive shift
is immaterial since the coroots test differences of coordinates. -/
def HasSpectrum (μ : Fin n → ℕ) (u : Fin n → ℝ) (ξ : Module.Dual ℂ C.fullCartan.h) : Prop :=
  ∃ σ : Equiv.Perm (Fin n ⊕ Fin n), (∀ i, quaternionicGrading μ (σ i) = quaternionicGrading μ i) ∧
    C.fullCoordinates.IsDiagonalParameter ξ (quaternionicSpectrum μ u ∘ σ.symm)

theorem angular_at_spectrum (hD : D.HasKillingNorm) {μ : Fin n → ℕ} {u : Fin n → ℝ}
    {ξ : Module.Dual ℂ C.fullCartan.h} (hu : SymmetricExponents μ u) (hv : C.HasSpectrum μ u ξ) :
    ∃ F : Angular P C.fullCartan (quaternionicLists hu).data,
      F.H₀ = C.grading μ ∧ F.parameter = ξ := by
  obtain ⟨σ,hg,hv⟩ := hv
  have hd := quaternionic_distinct (quaternionicLists hu)
  refine ⟨(C.angular hD hu).reorderGrade hd hg,rfl,
    (C.angular hD hu).reorderGrade_parameter hd hg ξ ?_⟩
  intro α i j hij hα
  have h := hv α (σ i) (σ j) (σ.injective.ne hij) hα
  simp only [Function.comp_apply, Equiv.symm_apply_apply] at h
  exact h

end Matrices
end TypeC
end ClassicalFPP.SectionNine
