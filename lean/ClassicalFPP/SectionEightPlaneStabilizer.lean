import ClassicalFPP.RegularTripleStabilizer
import ClassicalFPP.CartanFixedCentralVector
import ClassicalFPP.SectionEightScalarElement
import ClassicalFPP.SectionEightPlaneCayley

/-! A point in the compact centralizer of the split grading fixes
the two root directions of each individual plane. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*r + δ)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n


theorem fixes_split_planes (σ : (𝔤) ≃ₗ⁅ℂ⁆ (𝔤))
    (hs : σ ((C.scalarElement : P.k) : 𝔤) = ((C.scalarElement : P.k) : 𝔤))
    (h : σ (C.splitElement hd) = C.splitElement hd) (i : Fin r) :
    σ (C.splitPositive hd i) = C.splitPositive hd i ∧
      σ (C.splitNegative hd i) = C.splitNegative hd i := by
  let d (j : Fin r) := (r:ℂ) - j.val
  have hn (j : Fin r) : d j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast j.isLt.ne')
  have hi : Function.Injective fun j ↦ d j ^ 2 := by
    intro j k he
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he|he
    · apply Fin.ext
      exact_mod_cast (show (j.val:ℂ) = k.val from sub_right_inj.mp he)
    have hx := congrArg Complex.re he
    simp only [d,Complex.sub_re,Complex.natCast_re,Complex.neg_re] at hx
    have hj : (j.val:ℝ) < r := by exact_mod_cast j.isLt
    have hk : (k.val:ℝ) < r := by exact_mod_cast k.isLt
    linarith
  exact fixes_regular_triples (fun j ↦ ((C.splitCoroot hd j : P.k) : 𝔤))
    (C.splitPositive hd) (C.splitNegative hd) (C.split_triple hd)
    (C.splitAxis_commute hd) (C.splitCoroot_commute hd) d hn hi _
    (fun j ↦ C.plane_signs (planeFirst hd j) (planeSecond hd j)) σ hs h i

variable [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
  (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)

include hA hK in
/-- Connectedness is needed only for the ambient compact group. The
centralizer may have several components, for instance on a cover. -/
theorem point_fixes_planes (p : (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)
    (h : atPoint p P.adjoint (C.splitElement hd) = C.splitElement hd) (i : Fin r) :
    atPoint p P.adjoint (C.splitPositive hd i) = C.splitPositive hd i ∧
      atPoint p P.adjoint (C.splitNegative hd i) = C.splitNegative hd i := by
  let σ := atPointLieEquiv p P.adjoint P.preservesBracket
  have hσ (X : 𝔤) : σ X = atPoint p P.adjoint X := atPointLieEquiv_apply _ _ _ _
  have hs : σ ((C.scalarElement : P.k) : 𝔤) = ((C.scalarElement : P.k) : 𝔤) :=
    (hσ _).trans (P.adjoint_fixed_of_commutes hA hK _ C.scalarElement_central p)
  rw [← hσ,← hσ]
  exact C.fixes_split_planes hd σ hs ((hσ _).trans h) i

end ClassicalFPP.SectionEight.StarCoordinates
