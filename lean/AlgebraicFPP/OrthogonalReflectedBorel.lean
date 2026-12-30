import SharedGK.Modules.Basic
import AlgebraicFPP.OrthogonalLastTangent
import AlgebraicFPP.CompactHighestOccurrence
import ClassicalFPP.PointRepresentation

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
    {B V : Type} [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
    (M : Matrices D (m+1) false)

theorem lastReflection_involutive {s : P.k ≃ₗ⁅ℂ⁆ P.k} (hs : M.IsLastReflection s) :
    Function.Involutive s := by
  intro X
  apply M.compact_injective
  rw [hs,hs]
  ext i j
  change M.compact X (lastPermutation (lastPermutation i)) (lastPermutation (lastPermutation j)) =
    M.compact X i j
  simp [lastPermutation]

/-- The opposite orientation of an even orthogonal partition
is obtained by applying a reflection to a single highest vector. -/
theorem reflected_highest_vector (f : B →ₐc[ℂ] (ℂ ⊗[ℝ] A₀))
    (c : TauCeti.Comodule ℂ B V) (p : WithConv (B →ₐ[ℂ] ℂ))
    {s : P.k ≃ₗ⁅ℂ⁆ P.k} (hs : M.IsLastReflection s)
    (hc : ∀ X, conjugateTangent p (P.compactDifferential f X) = P.compactDifferential f (s X))
    (κ : Fin (m+1) → ℕ)
    (hv : D.HasHighestVector (corestrictRationalComodule f.toCoalgHom c)
      (weight M.q (TypeC.row κ))) :
    D.HasHighestVector (corestrictRationalComodule f.toCoalgHom c)
      (rowWeight (D := D) M.e (negative κ)) := by
  obtain ⟨v,hv,h₁,h₂⟩ := hv
  let d := corestrictRationalComodule f.toCoalgHom c
  let a := atPoint p.ofConv c
  have he (X : P.k) : P.compactRationalAction d X (a v) =
      a (P.compactRationalAction d (s X) v) := by
    apply P.compactDifferential_conjugate f c p
    exact (hc (s X)).trans (congrArg (P.compactDifferential f)
      (M.lastReflection_involutive hs X))
  refine ⟨a v,?_,?_,?_⟩
  · intro h
    apply hv
    have h' : pointRepresentation c p v = 0 := h
    have eq := congrArg (fun F : Module.End ℂ V ↦ F v)
      (map_mul (pointRepresentation c) p⁻¹ p)
    simpa only [inv_mul_cancel, map_one, Module.End.mul_apply, h', map_zero,
      Module.End.one_apply, eq_comm] using eq
  · intro H
    rw [he,M.lastReflection_cartan hs,h₁,map_smul,M.lastCartan_weight]
  · intro Y
    have h : P.compactRationalAction d (s (Y : P.k)) v = 0 :=
      h₂ ⟨_,M.lastReflection_positive hs Y⟩
    rw [he,h,map_zero]

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
