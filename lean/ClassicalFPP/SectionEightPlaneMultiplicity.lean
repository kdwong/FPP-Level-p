import ClassicalFPP.SectionEightPlaneMultiplicityBound
import ClassicalFPP.SectionEightPlanePairing
import ClassicalFPP.SectionEightAreaIntertwiners

/-! The full algebraic compact centralizer and its exterior multiplicity. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups Representation
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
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
/-- The compact inducing subgroup need only fix the regular split
element and contain the traceless plane diagonals in its Lie algebra.
Its exterior intertwiners are exactly the $r$ area coordinates. -/
theorem plane_multiplicity (hδ : δ ≤ 1)
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
    (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
    (hfix : ∀ k, atPoint ((p k).comp R.coordinate.toAlgHom) P.adjoint (C.splitElement hd) =
      C.splitElement hd) :
    ∃ L : (Fin r → ℂ) ≃ₗ[ℂ] τ.IntertwiningMap σ,
      ∀ y v, b (L y v) = areaDual δ y (e v) := by
  have ha : ∀ y k v, areaDual δ y (e (τ k v)) = ψ k * areaDual δ y (e v) := by
    intro y k v
    exact C.areaDual_twisted hd hA hK _ (hfix k) ε hs (e v) _ _ (hψ k) (he k v) y
  have hspan := C.plane_multiplicity_bound hd R p hp ε hs ψ hψ e b he hb ht hδ
  exact ⟨equivOfAreas ψ e b ha hb hspan,equivOfAreas_apply ψ e b ha hb hspan⟩

end ClassicalFPP.SectionEight.StarCoordinates
