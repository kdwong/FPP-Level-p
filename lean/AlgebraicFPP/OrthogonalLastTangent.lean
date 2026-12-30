import SharedGK.Modules.Basic
import AlgebraicFPP.CompactSwapMatrix
import AlgebraicFPP.CompactConjugateTangent
import AlgebraicFPP.OrthogonalLastPositive

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeBD
open Rows TypeC
variable {n m : ℕ} {odd : Bool}
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
attribute [local instance 100] LieRing.ofAssociativeRing
open Matrix
namespace Matrices

open CategoryTheory Langlands.HarishChandra ABPTV
open WithConv
variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
    {B : Type} [CommRing B] [HopfAlgebra ℂ B]
    (M : Matrices D (m+1) false) (f : B →ₐc[ℂ] (ℂ ⊗[ℝ] A₀))

local notation "I" => Fin 0 ⊕ Fin (m+1) ⊕ Fin (m+1)

/-- A reflection of the final real plane in the defining
representation induces an automorphism of the connected Lie algebra.
The reflection itself need not belong to the connected group. -/
theorem last_reflection_of_matrix
    (hf : Function.Surjective (coordinateTangentMap f))
    (d : TauCeti.Comodule ℂ B (I → ℂ))
    (hd : ∀ X, P.compactRationalAction
      (corestrictRationalComodule f.toCoalgHom d) X = (M.compact X).toLin')
    (p : WithConv (B →ₐ[ℂ] ℂ)) (hp : ∀ (v : I → ℂ) (i : I),
      atPoint p.ofConv d v i = v (lastPermutation i)) :
    ∃ s : P.k ≃ₗ⁅ℂ⁆ P.k, M.IsLastReflection s ∧
      ∀ X, conjugateTangent p (P.compactDifferential f X) = P.compactDifferential f (s X) := by
  have hl (X : P.k) := P.compactDifferential_onto f hf
    (conjugateTangent p (P.compactDifferential f X))
  choose u hu using hl
  have he (X : P.k) : M.compact (u X) =
      Matrix.reindexLieEquiv (lastPermutation (m := m)).symm (M.compact X) := by
    refine compact_swap_matrix lastPermutation _ _ (fun v i ↦ ?_)
    have e := P.compactDifferential_conjugate f d p X (u X) (hu X).symm v
    have hpv : atPoint p.ofConv d v = fun j ↦ v (lastPermutation j) := funext (hp v)
    dsimp only at e
    rw [hd,hd,hpv] at e
    exact (congrFun e i).trans (hp _ i)
  have hsw : Function.Involutive (lastPermutation (m := m)) :=
    fun i ↦ Equiv.swap_apply_self _ _ i
  exact ⟨compact_swap_equiv lastPermutation hsw M.compact M.compact_injective u he, he,
    fun X ↦ (hu X).symm⟩

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
