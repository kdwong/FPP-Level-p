import AlgebraicFPP.Symplectic.AllCompactMultiplicities

/-! Compact multiplicity bounds via the actual restriction of the source. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open TauCeti.Comodule ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CartanPair

universe u
variable {A₀ B g₀ l : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]

variable (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation]
    (M : GKCoordinates B l) [M.Presentation]
    (N : OrdinaryInduction.NormalizedData P.pairCoordinates M)


theorem ordinary_multiplicity_le
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{u} M)
    (S : Representations.{u} P.pairCoordinates) (hs : S = P.ordinaryMember M N χ Z)
    {V : Type u} [AddCommGroup V] [Module ℂ V]
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) V)
    (h : P.AllCompactMultiplicities M N χ Z)
    (r : (ℂ ⊗[ℝ] A₀) →ₐc[ℂ] B) (hr : N.parabolicData.compact.coordinate = r)
    (b : ℕ) (hb :
      letI := corestrictRationalComodule r.toCoalgHom c
      letI := Z.coaction
      Module.finrank ℂ (Hom ℂ B V Z.V) ≤ b) :
    letI := c
    letI := S.coaction
    Module.finrank ℂ (Hom ℂ (ℂ ⊗[ℝ] A₀) V S.V) ≤ b := by
  subst S r
  letI := c
  letI := (P.ordinaryMember M N χ Z).coaction
  exact (h c).trans_le hb

end ClassicalFPP.CartanPair
