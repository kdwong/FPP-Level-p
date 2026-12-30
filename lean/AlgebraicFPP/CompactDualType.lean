import AlgebraicFPP.CompactRealization
import ClassicalFPP.RationalCompactForms
import ClassicalFPP.RealPointHermitianAlgebraic
import ClassicalFPP.RationalHermitianForm
import ClassicalFPP.GoodRangeUnitaryReflection
import ClassicalFPP.CompactTypeDescent

/-! Compact types of the restricted Hermitian dual. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open ClassicalFPP.Representations ClassicalFPP.RationalComodule WithConv
open scoped TensorProduct

namespace ClassicalFPP.ABPTV

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P : CartanPair A₀ g₀} [R : P.pairCoordinates.Presentation]
  (X : Representations.{0} P.pairCoordinates)

local notation "A" => ℂ ⊗[ℝ] A₀

variable (hr : P.AdjointDefinedOverReal)

variable (γ' : PairConjugation P.pairCoordinates)
local notation "γ" => γ'
local notation "D" => restrictedHermitianDual X (γ) R.separates P.preservesBracket
local notation "ev" => restrictedHermitianEvaluation X (γ) R.separates P.preservesBracket

open CompactHecke

variable (K : CompactRealization A₀)

include K in
/-- Every compact type in an algebraic module also occurs in its restricted
Hermitian dual. An equivariant retraction to the type and a positive
invariant form on the type give an explicit nonzero embedding. -/
theorem compactType_occurs_in_dual_of_fixed_points
    (hfix : ∀ k : K.K, (γ).coordinate.point (K.complexPoints k) = K.complexPoints k)
    (δ : CompactType A₀) (ho : δ.Occurs X.coaction) :
    δ.Occurs (D).coaction := by
  letI : MeasurableSpace K.K := borel K.K
  letI : BorelSpace K.K := ⟨rfl⟩
  let ε := K.complexPoints
  let l := compactIntegral ε K.regular
  letI := δ.action
  letI := X.coaction
  letI := (D).coaction
  obtain ⟨i, hi⟩ := ho
  have hj := simple_hom_injective δ.action X.coaction δ.simple.2 i hi
  obtain ⟨q, hq, hqi⟩ := exists_colinear_generalized_inverse δ.action X.coaction
    R.separates l (compactIntegral_isLeftIntegral ε K.regular K.separating)
    (compactIntegral_one ε K.regular) i.toLinearMap i.map_coact
  have hret (u : Fin δ.dim → ℂ) : q (i u) = u := hj (hqi u)
  obtain ⟨b, _, hb, hp⟩ := exists_positive_invariant_form_of_compactPoints ε K.regular δ.action
  have hinv := hermitian_at_complexPoints_of_fixedPoints (γ).coordinate δ.action b
    ε K.separating hfix hb
  let F : (Fin δ.dim → ℂ) →ₗ[ℂ] FullHermitianDual X.V := (b.comp q).flip
  have hF (p : WithConv ((A) →ₐ[ℂ] ℂ)) (y : Fin δ.dim → ℂ) (x : X.V) :
      F (atPoint p.ofConv δ.action y) x =
        F y (atPoint ((γ).coordinate.point p⁻¹).ofConv X.coaction x) := by
    have h := hinv p (atPoint ((γ).coordinate.point p⁻¹).ofConv δ.action (q x)) y
    rw [(γ).coordinate.point_inv, ← atPoint_convMul, mul_inv_cancel, atPoint_convOne] at h
    change b (q x) (atPoint p.ofConv δ.action y) =
      b (q (atPoint ((γ).coordinate.point p⁻¹).ofConv X.coaction x)) y
    rw [← atPoint_natural _ q hq, (γ).coordinate.point_inv]
    exact h
  let j := restrictedHermitianLift X (γ) R.separates δ.action P.preservesBracket F hF
  refine ⟨j, ?_⟩
  intro hz
  let : Nontrivial (Fin δ.dim → ℂ) := δ.simple.1
  obtain ⟨u, hu⟩ := exists_ne (0 : Fin δ.dim → ℂ)
  have h : ev (j.toLinearMap u) (i u) = b (q (i u)) u :=
    restrictedHermitianLift_evaluation X (γ) R.separates δ.action P.preservesBracket F hF u (i u)
  rw [hret, hz, LinearMap.zero_apply, map_zero, LinearMap.zero_apply] at h
  have hpos := hp u hu
  rw [← h] at hpos
  exact lt_irrefl 0 hpos

include K in
/-- For the original real form the compact points are fixed by
complex conjugation on the coordinate algebra. -/
theorem compactType_occurs_in_hermitianDual (δ : CompactType A₀) (ho : δ.Occurs X.coaction) :
    δ.Occurs (restrictedHermitianDual X (P.pairCoordinatesConjugation hr)
      R.separates P.preservesBracket).coaction :=
  compactType_occurs_in_dual_of_fixed_points X (P.pairCoordinatesConjugation hr) K
    (fun k ↦ complexificationConjugation_fixed_realPoint (K.point k).ofConv) δ ho

end ClassicalFPP.ABPTV
