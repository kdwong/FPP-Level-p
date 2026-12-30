import AlgebraicFPP.Symplectic.CyclicReal
import AlgebraicFPP.HCForms

noncomputable section

open Module LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CyclicSpace
open Oscillator RationalComodule

attribute [local instance 100] LieRing.ofAssociativeRing
variable {g₀ : Type} [LieRing g₀] [LieAlgebra ℝ g₀] {σ : Type} [Fintype σ]
  (ρ : (ℂ ⊗[ℝ] g₀) →ₗ⁅ℂ⁆ Module.End ℂ (MvPolynomial σ ℂ))
local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "W" => LinearMap.range (orbit ρ 1)

variable {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀] (Q : CartanPair A₀ g₀)
  [R : Q.pairCoordinates.Presentation]
local notation "A" => ℂ ⊗[ℝ] A₀

/-- Joint simplicity, admissibility and positivity of the cyclic space.
The differential of the scalar compact direction acts by the degree
operator plus a scalar. -/
theorem unitary_cyclic
    (hskew : ∀ (x : g₀) p q, form (ρ (1 ⊗ₜ[ℝ] x) p) q = -form p (ρ (1 ⊗ₜ[ℝ] x) q))
    (D : AlgebraicGroupLieAlgebra ℂ A) (b : ℂ)
    (hz : ∀ p, ρ (Q.inclusion D) p = euler σ p + b • p)
    (c : TauCeti.Comodule ℂ A (W)) (h : Q.pairCoordinates.Equations c (action ρ 1))
    (hk : ∀ k : A₀ →ₐ[ℝ] ℝ, ∀ p q : W,
      restrictedForm ρ (atPoint (complexPoint A₀ k) c p) (atPoint (complexPoint A₀ k) c q) =
        restrictedForm ρ p q) :
    ∃ X : HC.{0} R.pair, (ABPTV.inCoordinates (P := Q.pairCoordinates) R X).IsIrreducible ∧
      ABPTV.IsUnitarizable (P := Q) R X ∧ ∃ v : X.obj.V,
        v ≠ 0 ∧ ∀ x (z : ℂ), ρ x 1 = z • 1 → X.obj.lieAction x v = z • v := by
  have hs : JointlySimple c (action ρ 1) :=
    simple_polynomials (fun x : g₀ ↦ 1 ⊗ₜ[ℝ] x) ρ (stable_complexification ρ)
      hskew (Q.inclusion D) b hz c
  have hf := finite_of_degree ρ Q.pairCoordinates c h D b hz
  let X := harishChandra (action ρ 1) Q.pairCoordinates c h hs hf
  let Y := ABPTV.inCoordinates (P := Q.pairCoordinates) R X
  have he : Y.coaction = c :=
    harishChandra_coaction (action ρ 1) Q.pairCoordinates c h hs hf
  refine ⟨X, ?_, ?_, generator ρ 1, generator_nonzero ρ 1 one_ne_zero, ?_⟩
  · change JointlySimple Y.coaction (action ρ 1)
    rw [he]
    exact hs
  · have hi : ∀ (k : A₀ →ₐ[ℝ] ℝ) p q, restrictedForm ρ (atPoint (complexPoint A₀ k) Y.coaction p)
        (atPoint (complexPoint A₀ k) Y.coaction q) = restrictedForm ρ p q := by
      rw [he]
      exact hk
    exact ⟨⟨restrictedForm ρ, restrictedForm_symm ρ, hi,
      fun x ↦ restrictedForm_skew ρ _ (hskew x)⟩, restrictedForm_pos ρ⟩
  intro x z hx
  exact Subtype.ext hx

end ClassicalFPP.CyclicSpace
