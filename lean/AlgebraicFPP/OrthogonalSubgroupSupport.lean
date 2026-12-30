import AlgebraicFPP.GeneratedCentralizer
import ClassicalFPP.PairedMatrixEnvelope

/-! The compact algebraic subgroup of a paired orthogonal summand. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
local notation "B" => ℂ ⊗[ℝ] A
local notation "G" => WithConv (A →ₐ[ℝ] ℝ)

open Langlands.HarishChandra
attribute [local instance 100] LieRing.ofAssociativeRing

variable {J : Type} [Fintype J] [DecidableEq J]
  (o : J → J) (ho : Function.Involutive o)
  (hc : 2 < Fintype.card J)
  {g : Type} [LieRing g] [LieAlgebra ℂ g]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))]
  (P : GKCoordinates (ℂ ⊗[ℝ] A) g) [R : P.Presentation]
  (φ : g ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix o))
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A)) (hr : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A))
  (hk : ∀ x : ℂ ⊗[ℝ] A, x * x = x → x = 0 ∨ x = 1)
  (s : Set J) (hs : ∀ i, o i ∈ s ↔ i ∈ s)
  (U : Set (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)))
  (hU : ∀ D ∈ U, Supported s (φ (P.inclusion D)).val)

local notation "L₀" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix o)
local notation "Mat₀" => Matrix J J ℂ

include ho hc hA hr hk hs hU in
/-- A summand of the defining orthogonal space is preserved after
algebraic closure. No assumption on descent of the defining module is
needed, including for a spin cover. -/
theorem tangent_supported (E : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] coordinate U)) :
    Supported s (φ (P.inclusion (coordinateTangentMap (restrict U) E))).val := by
  let f : g →ₗ⁅ℂ⁆ Mat₀ := (L₀).incl.comp φ.toLieHom
  let T := (UniversalEnvelopingAlgebra.lift ℂ f).range
  have ht (i j) : (orthogonalPairingRootVector o ho i j).val ∈ T := by
    let X := orthogonalPairingRootVector o ho i j
    refine ⟨UniversalEnvelopingAlgebra.ι ℂ (φ.symm X),?_⟩
    change UniversalEnvelopingAlgebra.lift ℂ f (UniversalEnvelopingAlgebra.ι ℂ (φ.symm X)) = X.val
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    exact congrArg Subtype.val (φ.apply_symm_apply X)
  let Y := φ (P.inclusion (coordinateTangentMap (restrict U) E))
  refine supported_of_commutes o hs (M := Y.val) ?_ ?_
  · intro i j
    exact neg_eq_iff_eq_neg.mp
      ((mem_orthogonalPairingLieAlgebra_iff o ho _).mp Y.property i j).symm
  intro i j hi hj
  exact tangent_commutes U hA hr hk P f _ (single_mem_of_paired o ho hc T ht i j)
    (fun D hD ↦ (hU D hD).commutes_single hi hj) E

end ClassicalFPP.CompactFactor
