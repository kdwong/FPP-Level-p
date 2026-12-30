import AlgebraicFPP.UnitaryAngularRestriction

/-! Cancellation of the split exponent and modular correction on all compact axes. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

local notation "I" => Fin (p+q)
local notation "M" => UnitaryMatrixLie p q

open SectionSix

/-- Both parts of the inducing weight which are odd under the
split reflection disappear on the compact Cartan. -/
theorem inducing_even_part (t : I → ℂ)
    (ht : ∀ i, t (unitarySplitReflection Q.order i) = t i) :
    (∑ i, ((d.leviContent (Q.order i).1 + d.splitExponent (Q.order i) +
      d.splitRho (Q.order i) : ℝ) : ℂ) * t i) =
      ∑ i, (d.leviContent (Q.order i).1 : ℂ) * t i := by
  let f (i : I) := ((d.splitExponent (Q.order i) : ℂ) + d.splitRho (Q.order i)) * t i
  let e := (unitarySplitReflection_involutive Q.order).toPerm
  have he (i : I) : f (e i) = -f i := by
    change ((d.splitExponent (Q.order (unitarySplitReflection Q.order i)) : ℂ) +
        d.splitRho (Q.order (unitarySplitReflection Q.order i))) *
        t (unitarySplitReflection Q.order i) = _
    rw [unitarySplitExponent_reflection,unitarySplitRho_reflection,ht]
    simp only [Complex.ofReal_neg,f]
    ring
  have hz := Equiv.sum_comp e f
  simp only [he,Finset.sum_neg_distrib] at hz
  have hz' : ∑ i, f i = 0 := by linear_combination -(1 / 2 : ℂ) * hz
  rw [← sub_eq_zero,← Finset.sum_sub_distrib,← hz']
  apply Finset.sum_congr rfl
  intro i _
  simp only [f,Complex.ofReal_add]
  ring

/-- The rational angular character and the normalized Borel
coefficient have the same differential on the inducing compact group. -/
theorem angular_borel_tangent (hd : d.IsValid) (Z : AlgebraicGroupLieAlgebra ℂ D) :
    d.angularTrace 0 (C.lie (Q.borelPair.inclusion Z).val) =
      unitaryNormalizedBorelDifferential Q (Q.borelPair.inclusion Z) := by
  let t := diag (unitarySplitBorelMatrix Q (Q.borelPair.inclusion Z))
  have ht (i : I) : t (unitarySplitReflection Q.order i) = t i :=
    unitaryBorelCompactTangent_reflection Q Q.borelPairPresentation.separates Z i
  exact (Q.angular_split_trace hd _ t (Q.inducing_diagonal Z)).trans
    (Q.inducing_even_part t ht).symm

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
