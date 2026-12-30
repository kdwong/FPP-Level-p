import ClassicalFPP.SectionEightPlaneTests
import ClassicalFPP.SectionEightRestrictedAreaBound
import Mathlib.RepresentationTheory.Intertwining

/-! The tangent space of the compact inducing subgroup already bounds
the multiplicity of the twisted exterior square. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups Representation
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 180000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
namespace ClassicalFPP.SectionEight.StarCoordinates
open Areas RationalComodule

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*r + δ)
  {B K V W : Type} [CommRing B] [HopfAlgebra ℂ B]
  [Group K] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {Q : GKCoordinates B (ℂ ⊗[ℝ] g)} (R : GKCoordinates.CompactRestriction P.pairCoordinates Q)
  (p : K → B →ₐ[ℂ] ℂ) (hp : SeparatingPointFamily p)
  (ε : ℝ) (hs : ε = 1 ∨ ε = -1)
  {τ : Representation ℂ K V} {σ : Representation ℂ K W}
  (ψ : K → ℂ) (hψ : ∀ k, ψ k ≠ 0)
  (e : V ≃ₗ[ℂ] alternating (Index r δ)) (b : W ≃ₗ[ℂ] ℂ)
  (he : ∀ k v, C.exteriorDirection hd ε (e (τ k v)) =
    ψ k • atPoint ((p k).comp R.coordinate.toAlgHom) P.adjoint (C.exteriorDirection hd ε (e v)))
  (hb : ∀ k w, b (σ k w) = ψ k * b w)
  (ht : ∀ i, ((C.planeTest hd i : P.k) : ℂ ⊗[ℝ] g) ∈ Q.inclusion.range)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "I" => Index r δ

include hp hs hψ he hb ht in
/-- Restricting an intertwining map to the coordinate wedges gives
zero on all wedges except those inside one plane. -/
theorem plane_multiplicity_bound (hδ : δ ≤ 1) (u : τ.IntertwiningMap σ) :
    ∃ y : Fin r → ℂ, ∀ v : V, b (u v) = areaDual (r := r) δ y (e v) := by
  have hε : (ε:ℂ) ≠ 0 := by rcases hs with rfl|rfl <;> norm_num
  exact Areas.restricted_area_bound (A := ℂ ⊗[ℝ] A) (B := B) (g := ℂ ⊗[ℝ] g)
    (K := K) (V := V) (W := W) (P := P.pairCoordinates) (Q := Q)
    (r := r) (δ := δ) (τ := τ) (σ := σ)
    R P.adjoint_differential p hp ψ hψ (C.exteriorDirection hd ε)
    (C.exteriorDirection_injective hd ε) e b he hb
    (fun i ↦ ((C.planeTest hd i : P.k) : 𝔤)) ht (ε:ℂ) hε (C.test_weight hd ε hs) hδ u

end ClassicalFPP.SectionEight.StarCoordinates
