import ClassicalFPP.HighestWeightZero
import ClassicalFPP.RationalCompactGKModule
import ClassicalFPP.ConnectedLieSubspaces
import ClassicalFPP.CartanPairConnectedIntertwiners

/-! The zero-highest-weight compact type for an original connected compact algebraic pair. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CartanPair

attribute [local instance] LieRing.ofAssociativeRing

/-- Highest-weight uniqueness and connected rational equivariance identify the
original zero-highest-weight compact type with the trivial representation. -/
theorem compactType_zero_highest_trivial
    {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
    [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation] [IsKilling ℂ P.k]
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hconn : ∀ e : ℂ ⊗[ℝ] A₀, e * e = e → e = 0 ∨ e = 1)
    (D : CompactWeightData P) (δ : CompactType A₀) (hδ : D.IsHighestWeight δ 0) :
    ∃ e : (Fin δ.dim → ℂ) ≃ₗ[ℂ] ℂ,
      ∀ (p : (ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ) (w : Fin δ.dim → ℂ),
        e (atPoint p δ.action w) = e w := by
  let T := P.compactTypeGKModule hA δ
  letI := δ.action
  let a : P.k →ₗ⁅ℂ⁆ Module.End ℂ (Fin δ.dim → ℂ) := P.compactRationalAction δ.action
  letI : LieRingModule P.k (Fin δ.dim → ℂ) := LieRingModule.compLieHom _ a
  letI : LieModule ℂ P.k (Fin δ.dim → ℂ) := LieModule.compLieHom _ a
  letI : LieModule.IsIrreducible ℂ P.k (Fin δ.dim → ℂ) :=
    P.compactType_lieIrreducible_of_connected hA T hconn (P.compactTypeGKModule_irreducible hA δ)
  obtain ⟨v, hv, hcart, hpos⟩ := (P.compactTypeGKModule_highest_iff hA D δ 0).mp hδ
  have hv' : IsHighestWeightVector D.h (positiveRootSubalgebra D.h D.positiveElement) 0 v := by
    refine ⟨hv, (LieModule.mem_weightSpace _ _).mpr hcart, ?_⟩
    intro X hX
    exact hpos ⟨X, hX⟩
  obtain ⟨e, _, he⟩ := exists_linearEquiv_of_highestWeight_zero D.h D.positiveElement D.regular v hv'
  letI : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) ℂ := trivial
  have ht (L : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₀)) (a : ℂ) : lieAction ℂ L a = 0 := by
    change LinearMap.tensorComponent (tangentFunctional (ℂ ⊗[ℝ] A₀) L)
      (a ⊗ₜ[ℂ] (1 : ℂ ⊗[ℝ] A₀)) = 0
    have h1 : tangentFunctional (ℂ ⊗[ℝ] A₀) L 1 = 0 := by
      change Coalgebra.counit (R := ℂ) (L.val 1) = (0 : ℂ)
      simp
    rw [LinearMap.tensorComponent_tmul, h1, zero_smul]
  have hf (L : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₀)) (w : Fin δ.dim → ℂ) :
      e (lieAction (Fin δ.dim → ℂ) L w) = lieAction ℂ L (e w) := by
    rw [ht]
    obtain ⟨X, rfl⟩ := P.compactTangentEquiv.surjective L
    exact he X w
  have hc := P.colinear_of_compactTangentIntertwining hA hconn e.toLinearMap hf
  refine ⟨e, ?_⟩
  intro p w
  have hh := (atPoint_natural p e.toLinearMap hc w).symm
  change e (atPoint p δ.action w) =
    LinearMap.tensorComponent p.toLinearMap (e w ⊗ₜ[ℂ] (1 : ℂ ⊗[ℝ] A₀)) at hh
  simpa only [LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply, map_one, one_smul] using hh

end ClassicalFPP.CartanPair
