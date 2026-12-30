import SharedGK.Modules.Basic
import AlgebraicFPP.GeneratedInvariants
import SharedGK.CharacterTwists.DeterminantData
import ClassicalFPP.RationalTwist

noncomputable section
open scoped Classical TensorProduct ComplexConjugate
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open Langlands.LinearAlgebraicGroups TauCeti.Comodule Module WithConv
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 470000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CompactFactor
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
open HopfAlgebra

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
local notation "B₀" => ℂ ⊗[ℝ] A
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)
variable (S : Set (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)))

/-- A character with zero differential on the generating directions
has zero differential on their real algebraic closure. -/
theorem tangent_character (χ : GroupLike ℂ (B₀))
    (hχ : ∀ D ∈ S, tangentFunctional (B₀) D (χ : B₀) = 0)
    (E : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] coordinate S)) :
    tangentFunctional (B₀) (coordinateTangentMap (restrict S) E) (χ : B₀) = 0 := by
  letI : TauCeti.Comodule ℂ (B₀) ℂ := TauCeti.Comodule.trivial
  let c := twist (V := ℂ) χ
  have h : c.coact 1 = (1 : ℂ) ⊗ₜ[ℂ] (χ : B₀) := by
    change shift ℂ (χ : B₀) ((1 : ℂ) ⊗ₜ[ℂ] (1 : B₀)) = _
    rw [shift,LinearMap.lTensor_tmul]
    simp
  have ht (D : 𝔨) : (letI := c; lieAction ℂ D 1) = tangentFunctional (B₀) D (χ : B₀) := by
    change LinearMap.tensorComponent (tangentFunctional (B₀) D) (c.coact 1) = _
    rw [h,LinearMap.tensorComponent_tmul,smul_eq_mul,mul_one]
  rw [← ht]
  exact tangent_fixed S c 1 (fun D hD ↦ (ht D).trans (hχ D hD)) E

/-- Traceless infinitesimal actions remain traceless on the algebraic
closure, by differentiation of the determinant character. -/
theorem tangent_trace {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (d : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) V)
    (hd : letI := d; ∀ D ∈ S, LinearMap.trace ℂ V (lieAction V D) = 0)
    (E : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] coordinate S)) :
    letI := d
    LinearMap.trace ℂ V (lieAction V (coordinateTangentMap (restrict S) E)) = 0 := by
  letI := d
  let b := Module.finBasis ℂ V
  let χ : GroupLike ℂ (B₀) := ⟨_, isGroupLikeElem_det_coefficientMatrix b⟩
  have ht (D : 𝔨) :
      tangentFunctional (B₀) D (χ : B₀) = LinearMap.trace ℂ V (lieAction V D) :=
    tangent_det_coefficientMatrix b D
  rw [← ht]
  exact tangent_character S χ (fun D hD ↦ (ht D).trans (hd D hD)) E

end ClassicalFPP.CompactFactor
