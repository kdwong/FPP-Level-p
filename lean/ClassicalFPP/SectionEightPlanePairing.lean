import ClassicalFPP.SectionEightPlaneFunctionals
import ClassicalFPP.SectionEightPlaneStabilizer
import ClassicalFPP.CartanTraceInvariant

/-! Invariance of the area functionals under all algebraic points of
the compact centralizer of the grading. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
open Areas
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*r + δ)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "I" => Index r δ
open RationalComodule
variable [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
  (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
  (p : (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ) (h : atPoint p P.adjoint (C.splitElement hd) = C.splitElement hd)

include hA hK h in
theorem areaDual_invariant (ε : ℝ) (hs : ε = 1 ∨ ε = -1) (B B' : alternating I)
    (he : C.exteriorDirection hd ε B' = atPoint p P.adjoint (C.exteriorDirection hd ε B))
    (y : Fin r → ℂ) : areaDual δ y B' = areaDual δ y B := by
  rw [areaDual_apply,areaDual_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (y i * ·)
  have hi := C.point_fixes_planes hd hA hK p h i
  have hop : atPoint p P.adjoint (C.oppositePlane hd ε i) = C.oppositePlane hd ε i := by
    unfold oppositePlane
    split
    · exact hi.2
    exact hi.1
  have ht := P.trace_invariant hA hK C.defining p (C.oppositePlane hd ε i)
    (C.exteriorDirection hd ε B)
  rw [hop,← he,C.trace_opposite hd ε hs,C.trace_opposite hd ε hs,areaDual_single,areaDual_single] at ht
  exact mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) ht

include hA hK h in
/-- The same formula for a twisted exterior square. Both compact types
carry the identical character on the centralizer. -/
theorem areaDual_twisted (ε : ℝ) (hs : ε = 1 ∨ ε = -1) (B B' : alternating I)
    (a : ℂ) (ha : a ≠ 0)
    (he : C.exteriorDirection hd ε B' = a • atPoint p P.adjoint (C.exteriorDirection hd ε B))
    (y : Fin r → ℂ) : areaDual δ y B' = a * areaDual δ y B := by
  have hf : C.exteriorDirection hd ε (a⁻¹ • B') = atPoint p P.adjoint (C.exteriorDirection hd ε B) := by
    rw [map_smul,he,inv_smul_smul₀ ha]
  have hi := C.areaDual_invariant hd hA hK p h ε hs B _ hf y
  rw [← hi,map_smul,smul_eq_mul,mul_inv_cancel_left₀ ha]

end ClassicalFPP.SectionEight.StarCoordinates
