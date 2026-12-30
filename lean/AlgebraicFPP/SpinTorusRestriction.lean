import AlgebraicFPP.SpinTorusAxes
import AlgebraicFPP.GeneratedTorus
import ClassicalFPP.PairCoordinateAdjointTransport

/-! The common half-turn on a closed orthogonal subgroup. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 540000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven

variable {I J : Type} [Fintype J] [DecidableEq J]
open CompactFactor ABPTV.InvariantDifferentials

variable {A₀ A₁ g₀ g₁ : Type}
  [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀] [LieAlgebra ℝ g₀]
  [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [CommRing A₁] [HopfAlgebra ℝ A₁] [LieRing g₁] [LieAlgebra ℝ g₁]
  [FiniteDimensional ℝ g₁] [IsSemisimple ℝ g₁]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
  {P₁ : CartanPair A₁ g₁} {D₁ : CompactWeightData P₁}
  {e : Basis I ℂ D.h} {f : Basis J ℂ D₁.h}

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "B" => ℂ ⊗[ℝ] A₁

open private ClassicalFPP.CompactFactor.laurent_connected from AlgebraicFPP.GeneratedTorus

/-- A subfamily of the rotation planes defines a spin torus on a closed
subgroup whenever the corresponding tangent vectors belong to it. -/
theorem SpinTorus.on_subgroup (R : SpinTorus D e) (j : J → I)
    (π : (A) →ₐc[ℂ] (B)) (hπ : Function.Surjective π)
    (he : ∀ i, coordinateTangentMap π (P₁.compactTangentEquiv (f i)) =
      P.compactTangentEquiv (e (j i))) : Nonempty (SpinTorus D₁ f) := by
  let s := (restrictTorus j).comp R.restrict
  have ht (i : J) : coordinateTangentMap s (diagonalLaurentTangent i) =
      coordinateTangentMap π ((2 : ℂ) • P₁.compactTangentEquiv (f i)) := by
    dsimp only [s]
    rw [coordinateTangentMap_comp,LieHom.comp_apply,
      restrictTorus_tangent,R.tangent,map_smul,he]
  letI := torus_tangent_finite (I := J)
  have hl : ∀ t, ∃ u, coordinateTangentMap π u = coordinateTangentMap s t := by
    intro t
    refine ⟨∑ i : J, torusCoordinates t i • ((2 : ℂ) • P₁.compactTangentEquiv (f i)),?_⟩
    calc
      _ = coordinateTangentMap s (∑ i : J, torusCoordinates t i • diagonalLaurentTangent i) := by
        simp only [map_sum,map_smul,ht,he]
      _ = _ := congrArg (coordinateTangentMap s) (diagonal_tangent_sum t).symm
  obtain ⟨u,hu⟩ := factor_of_tangent_image π hπ s WeightLattice.laurent_separates
    ClassicalFPP.CompactFactor.laurent_connected hl
  have hhalf (i : J) : ((halfTurn i).comp u.toAlgHom).comp π.toAlgHom = R.z := by
    apply AlgHom.ext
    intro x
    change halfTurn i (u (π x)) = R.z x
    rw [show u (π x) = restrictTorus j (R.restrict x) from DFunLike.congr_fun hu x]
    exact (DFunLike.congr_fun (restrictTorus_halfTurn j i) (R.restrict x)).trans
      (DFunLike.congr_fun (R.full_rotation (j i)) x)
  have hz : ∃ z : (B) →ₐ[ℂ] ℂ, ∀ i, (halfTurn i).comp u.toAlgHom = z := by
    cases isEmpty_or_nonempty J with
    | inl h => exact ⟨Bialgebra.counitAlgHom ℂ (B),fun i ↦ (h.false i).elim⟩
    | inr h =>
      obtain ⟨k⟩ := h
      refine ⟨(halfTurn k).comp u.toAlgHom,fun i ↦ AlgHom.ext fun y ↦ ?_⟩
      obtain ⟨x,rfl⟩ := hπ y
      exact DFunLike.congr_fun ((hhalf i).trans (hhalf k).symm) x
  obtain ⟨z,hz⟩ := hz
  refine ⟨u,z,hz,fun i ↦ ?_⟩
  apply SectionFour.coordinateTangentMap_injective_of_surjective π hπ
  rw [← LieHom.comp_apply,← coordinateTangentMap_comp,hu,ht]

end ClassicalFPP.SectionSeven
