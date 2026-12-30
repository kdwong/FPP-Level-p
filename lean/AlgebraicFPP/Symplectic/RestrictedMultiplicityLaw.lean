import AlgebraicFPP.Symplectic.OrdinaryCompactHomBound

/-! A branching inequality or equality for an entire family of normalized principal series. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open TauCeti.Comodule ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CartanPair

variable {A₀ B g₀ l : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]

variable (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation]
    (M : GKCoordinates B l) [M.Presentation]
    (N : OrdinaryInduction.NormalizedData P.pairCoordinates M)



theorem multiplicity_law
    (r : (ℂ ⊗[ℝ] A₀) →ₐc[ℂ] B) (hr : N.parabolicData.compact.coordinate = r)
    {I J T : Type} (n : T → ℕ)
    (c : ∀ t : T, TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) (Fin (n t) → ℂ))
    (H : T → I → Prop) (χ : I → J → PairCharacter N.parabolicData.parabolicPair)
    (h : ∀ i j Z, P.AllCompactMultiplicities M N (χ i j) Z)
    (Z : I → Representations.{0} M)
    (R : ℕ → Prop)
    (hb : ∀ t i, H t i →
      letI := corestrictRationalComodule r.toCoalgHom (c t)
      letI := (Z i).coaction
      R (Module.finrank ℂ (Hom ℂ B (Fin (n t) → ℂ) (Z i).V))) :
    ∀ t i j, H t i →
      letI := c t
      let S := P.ordinaryMember M N (χ i j) (Z i)
      letI := S.coaction
      R (Module.finrank ℂ (Hom ℂ (ℂ ⊗[ℝ] A₀) (Fin (n t) → ℂ) S.V)) := by
  subst r
  intro t i j ht
  exact (congrArg R (h i j (Z i) (c t))).mpr (hb t i ht)

end ClassicalFPP.CartanPair
