import ClassicalFPP.SectionFourCentralNonzeroCompactTrivial
import ClassicalFPP.SectionFourCentralSelectedCompactProduct
import ClassicalFPP.RationalProductRestriction

/-! The actual factor restrictions of the prescribed compact tensor product. -/

noncomputable section
open TauCeti.Comodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (mu : Fin n → ℤ) (s : ℕ) (hs : 2 * s ≤ n)
local notation "c" => signedContent mu
local notation "e" => zeroContentProductAxes c
local notation "r" => (contentLevelIndexSet c 0).card
local notation "m" => (nonzeroContentIndexSet c).card
local notation "c₁" => c ∘ (e).symm ∘ Sum.inl
local notation "c₂" => c ∘ (e).symm ∘ Sum.inr
local notation "Phi" => zeroContentProductComplexHopfEquiv c
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs mu
local notation "L" => centralOriginalCommonLeviComplexRestriction s hs mu
local notation "right" => originalCompactProductRightCoordinate n c (e) (Phi)
local notation "E" => zeroGradeCoordinateEquiv (c₂) (zeroContentProductAxes_zero_grading c)

/-- Restriction of the same zero-content compact factor, before its
original zero-grade identification. -/
def centralZeroFactorCompactRestriction :
    (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra r (c₂)) →ₐc[ℂ] T :=
  (L).comp (right)

/-- The original zero-grade compact map is the composite of these
same factor maps and the inverse zero-grade equivalence. -/
theorem centralZeroCompactRestriction_factor :
    (centralZeroFactorCompactRestriction mu s hs).comp (E).symm.toBialgHom =
      centralZeroCompactRestriction s hs mu := by
  exact BialgHom.comp_assoc (L) (right) (E).symm.toBialgHom

/-- Restriction of the specified compact tensor product is the tensor
of its actual factor restrictions. The original factor actions are retained. -/
theorem centralCompactProduct_corestriction
    (tau : CompactType (compactLeviCoordinateAlgebra m (c₁)))
    (sigma : CompactType (compactLeviCoordinateAlgebra r (c₂))) :
    corestrictRationalComodule (L).toCoalgHom
      (transportedProductRationalTensor tau.action sigma.action (Phi).symm.toBialgHom) =
      (letI := corestrictRationalComodule
         (centralNonzeroCompactRestriction mu hs).toCoalgHom tau.action
       letI := corestrictRationalComodule
         (centralZeroFactorCompactRestriction mu s hs).toCoalgHom sigma.action
       tensor ℂ T (Fin tau.dim → ℂ) (Fin sigma.dim → ℂ)) := by
  exact corestrict_transportedProductRationalTensor tau.action sigma.action
    (Phi).symm.toBialgHom (L)

/-- Transporting an original representation back to the same zero factor
and then restricting gives its already constructed common-Cartan action. -/
theorem centralZeroFactor_inverse_corestriction
    {W : Type} [AddCommGroup W] [Module ℂ W]
    (d : RationalRepresentation (compactSymplecticCoordinateAlgebra r) W) :
    corestrictRationalComodule (centralZeroFactorCompactRestriction mu s hs).toCoalgHom
      (corestrictRationalComodule (E).symm.toBialgHom.toCoalgHom d) =
      corestrictRationalComodule (centralZeroCompactRestriction s hs mu).toCoalgHom d := by
  rw [corestrictRationalComodule_comp, centralZeroCompactRestriction_factor]

end ClassicalFPP.SectionFour
