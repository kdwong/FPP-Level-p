import ClassicalFPP.SectionTenLeviProjection

/-! Infinitesimal characters for the Levi of a product parabolic. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionTen.ProductSystem

variable {L M N : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L]
  [LieRing M] [LieAlgebra ℂ M] [FiniteDimensional ℂ M] [IsKilling ℂ M]
  [LieRing N] [LieAlgebra ℂ N] [FiniteDimensional ℂ N] [IsKilling ℂ N]
  (E : N ≃ₗ⁅ℂ⁆ (L × M)) (C : PositiveCartan L) (D : PositiveCartan M)


attribute [local instance 100] LieRing.ofAssociativeRing

variable (l : LieSubalgebra ℂ L) (s : LieSubalgebra ℂ N)
  (hl : C.h ≤ l) (hs : (positive E C D).h ≤ s)
  (he : ∀ x, x ∈ s ↔ (E x).1 ∈ l)
local notation "G" => positive E C D
local notation "R" => fullSecond E s l he
local notation "F" => split E C D
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "Z" => Subalgebra.center ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ

open private ClassicalFPP.abelianLieCharacter from ClassicalFPP.CentralShiftPolynomial

variable {V W T : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup T] [Module ℂ T]

/-- Multiplication of the projected characters adds the two weights,
even if the weights are singular. The first Cartan projection need only
satisfy its one-sided congruence. -/
theorem levi_character
    (π : l →ₗ⁅ℂ⁆ Module.End ℂ V) (σ : M →ₗ⁅ℂ⁆ Module.End ℂ W)
    (ρ : s →ₗ⁅ℂ⁆ Module.End ℂ T) (j : V ⊗[ℂ] W →ₗ[ℂ] T) (hsur : Function.Surjective j)
    (hj : ∀ x y v w, j (π x v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] σ y w) = ρ ((R).symm (x,y)) (j (v ⊗ₜ[ℂ] w)))
    (μ : Module.Dual ℂ C.h) (ν : Module.Dual ℂ D.h)
    (hμ : ∃ p : Z (U l) →ₐ[ℂ] U C.h,
      (∀ z : Z (U l), z.val - inc (LieSubalgebra.inclusion hl) (p z) ∈
        positiveTerms (leviPositive C l)) ∧
      HasInfinitesimalCharacter π ((cartanEnvelopingEvaluation μ).comp p))
    (hν : HasInfinitesimalCharacter σ (D.centralCharacter ν)) :
    ∃ p : Z (U s) →ₐ[ℂ] U (G).h,
      (∀ z : Z (U s), z.val - inc (LieSubalgebra.inclusion hs) (p z) ∈
        positiveTerms (leviPositive (G) s)) ∧
      HasInfinitesimalCharacter ρ
        ((cartanEnvelopingEvaluation (join E C D (μ,ν + D.rho))).comp p) := by
  obtain ⟨p,hp,hχ⟩ := hμ
  refine ⟨projectionFactors (R) (F) p D.oppositeProjection,
    levi_projection E C D l s hl hs he p hp,?_⟩
  exact projectionFactors_character (R) (F) p D.oppositeProjection π σ ρ j hsur hj
    (ClassicalFPP.abelianLieCharacter μ) (ClassicalFPP.abelianLieCharacter (ν + D.rho))
    (ClassicalFPP.abelianLieCharacter (join E C D (μ,ν + D.rho)))
    (first_eval E C D μ (ν + D.rho)) (second_eval E C D μ (ν + D.rho)) hχ hν

end ClassicalFPP.SectionTen.ProductSystem
