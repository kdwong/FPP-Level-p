import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneFirstStable
import AlgebraicFPP.PlaneCompactFactors
import ClassicalFPP.ConnectedLieSubspaces
import ClassicalFPP.RationalCompactGKModule

/-! The normalizer of the even row algebra preserves the two tensor factors. -/
noncomputable section
open Module Langlands.RealCoveringGroups LieAlgebra WithConv
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.TwoRows
variable {M : Type} [AddCommGroup M] [Module ℂ M]
  {A B : Subalgebra ℂ (End ℂ M)} {u : M}
  (h : TwoRows A B) (P : TopProjection A u) (hu : u ≠ 0)


attribute [local instance 100] LieRing.ofAssociativeRing
variable {g I J : Type} [LieRing g] [LieAlgebra ℂ g]


open RationalComodule

variable {H : Type} [CommRing H] [HopfAlgebra ℝ H]
  {g₀ : Type} [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  (P : CartanPair H g₀) [ρ : P.pairCoordinates.Presentation]
  (hc : ∀ x : ℂ ⊗[ℝ] H, x*x = x → x = 0 ∨ x = 1)
  (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] H) M)
  (L : I → I → P.k) (K : J → J → P.k)
  (span : Submodule.span ℂ (Set.range (fun i : I × I ↦ L i.1 i.2) ∪
    Set.range (fun j : J × J ↦ K j.1 j.2)) = ⊤)
  {r : ℕ} {E : Fin r → P.k} {l : Fin r → ℕ}
  [Fintype J] [FiniteDimensional ℂ M]
  (U : CompactFactors (P.compactRationalAction c) L K E l)

local notation "C" => ℂ ⊗[ℝ] H
local notation "d" => P.compactRationalAction c

include hc span in
theorem at_point_product (p : WithConv ((C) →ₐ[ℂ] ℂ)) :
    ∃ (a : U.first ≃ₗ[ℂ] U.first) (b : U.second ≃ₗ[ℂ] U.second),
      ∀ v x, atPoint p.ofConv c (U.basis v x) = U.basis (a v) (b x) := by
  let S : M ≃ₗ[ℂ] M :=
    { atPoint p.ofConv c with
      invFun := atPoint (p⁻¹).ofConv c
      left_inv := fun v ↦ by
        change atPoint _ c (atPoint _ c v) = v
        rw [← atPoint_convMul c p⁻¹ p,inv_mul_cancel,atPoint_convOne]
      right_inv := fun v ↦ by
        change atPoint _ c (atPoint _ c v) = v
        rw [← atPoint_convMul c p p⁻¹,mul_inv_cancel,atPoint_convOne] }
  refine U.rows.normalize_product U.p U.nonzero U.q S
    (normalizes_of_generators _ _ _ fun i j ↦ ?_)
  let T := P.compactLiePair ρ.separates
  let X := atPoint p.ofConv T.adjoint (L i j)
  refine ⟨(d) X,preserves_first (P := T) inferInstance hc (d) L K U.rows span
    p.ofConv (L i j) (mem _ _ _ _),fun w ↦ ?_⟩
  letI := c
  have he := P.compactTangentEquiv_atPoint ρ.separates p (L i j)
  change atPoint p.ofConv c (lieAction (B := C) M (P.compactTangentEquiv (L i j)) w) =
    lieAction (B := C) M (P.compactTangentEquiv (atPoint p.ofConv (P.compactLiePair ρ.separates).adjoint (L i j))) (atPoint p.ofConv c w)
  rw [he]
  exact (lieAction_conjugate_atPoint c p _ _).symm

#print axioms at_point_product
end ClassicalFPP.SectionSeven.TwoRows
