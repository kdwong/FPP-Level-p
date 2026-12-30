import ClassicalFPP.SectionEightPlaneStabilizer
import ClassicalFPP.BlockTripleStabilizer

/-! Compact stabilizers of arbitrary nonnegative split heights. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*r + δ)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
open RationalComodule
variable (d : Fin r → ℝ)
  (hd₀ : ∀ i, 0 ≤ d i)
  (y : Fin r → ℂ) (hy : ∀ i j, d i = d j → y i = y j) (hz : ∀ i, d i = 0 → y i = 0)

/-- The split element with prescribed real heights. -/
def blockElement : 𝔤 := ∑ i, (d i : ℂ) • C.splitAxis hd i

include hd₀ hy hz in
theorem fixes_blocks (σ : (𝔤) ≃ₗ⁅ℂ⁆ (𝔤))
    (hs : σ ((C.scalarElement : P.k) : 𝔤) = ((C.scalarElement : P.k) : 𝔤))
    (h : σ (C.blockElement hd d) = C.blockElement hd d) :
    σ (∑ i, y i • C.splitPositive hd i) = ∑ i, y i • C.splitPositive hd i ∧
    σ (∑ i, y i • C.splitNegative hd i) = ∑ i, y i • C.splitNegative hd i := by
  have he (i j) (ha : (d i:ℂ)^2 = (d j:ℂ)^2) : (d i:ℂ) = d j := by
    apply congrArg Complex.ofReal
    have hb : d i ^ 2 = d j ^ 2 := by exact_mod_cast ha
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hb with hu|hu
    · exact hu
    linarith [hd₀ i,hd₀ j]
  exact fixes_block_triples (fun j ↦ ((C.splitCoroot hd j : P.k) : 𝔤))
    (C.splitPositive hd) (C.splitNegative hd) (C.split_triple hd)
    (C.splitAxis_commute hd) (C.splitCoroot_commute hd) (fun j ↦ (d j:ℂ)) he _
    (fun i ↦ C.plane_signs (planeFirst hd i) (planeSecond hd i)) σ hs h y
    (fun i j e ↦ hy i j (Complex.ofReal_injective e))
    (fun i e ↦ hz i (Complex.ofReal_eq_zero.mp e))

variable [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
  (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
  (p : (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)
  (h : atPoint p P.adjoint (C.blockElement hd d) = C.blockElement hd d)

include hd₀ hy hz hA hK h in
theorem point_fixes_blocks :
    atPoint p P.adjoint (∑ i, y i • C.splitPositive hd i) = ∑ i, y i • C.splitPositive hd i ∧
    atPoint p P.adjoint (∑ i, y i • C.splitNegative hd i) = ∑ i, y i • C.splitNegative hd i := by
  let σ := atPointLieEquiv p P.adjoint P.preservesBracket
  have hσ (X : 𝔤) : σ X = atPoint p P.adjoint X := atPointLieEquiv_apply _ _ _ _
  have hs : σ ((C.scalarElement : P.k) : 𝔤) = ((C.scalarElement : P.k) : 𝔤) :=
    (hσ _).trans (P.adjoint_fixed_of_commutes hA hK _ C.scalarElement_central p)
  rw [← hσ,← hσ]
  exact C.fixes_blocks hd d hd₀ y hy hz σ hs ((hσ _).trans h)

end ClassicalFPP.SectionEight.StarCoordinates
