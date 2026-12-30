import AlgebraicFPP.Symplectic.ParameterCompactEquiv

/-! Compact restriction before and after a change of chamber. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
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

variable {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
    {M : GKCoordinates B l} [M.Presentation]
    {N : OrdinaryInduction.NormalizedData P.pairCoordinates M}

variable {χ : PairCharacter N.parabolicData.parabolicPair}

variable {ψ : PairCharacter N.parabolicData.parabolicPair}

def CompactEquivalent (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation]
    (X Y : Representations.{0} P.pairCoordinates) : Prop :=
  letI := X.coaction
  letI := Y.coaction
  ∃ j : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A₀) X.V Y.V, Function.Bijective j

theorem ParameterCompactEquiv.compactEquivalent {Z : Representations.{0} M}
    (h : P.ParameterCompactEquiv M N χ ψ Z) :
    P.CompactEquivalent (P.ordinaryMember M N χ Z) (P.ordinaryMember M N ψ Z) := by
  obtain ⟨i,hi,_⟩ := h
  exact ⟨i,hi⟩

theorem compactEquivalent_through_iso {X X' Y' Y : Representations.{0} P.pairCoordinates}
    (i₀ : P.CompactEquivalent X X') (e : X' ≅ Y') (j₀ : P.CompactEquivalent Y' Y) :
    P.CompactEquivalent X Y := by
  letI := X.coaction
  letI := Y.coaction
  letI := X'.coaction
  letI := Y'.coaction
  obtain ⟨i,hi⟩ := i₀
  obtain ⟨j,hj⟩ := j₀
  let g := Representations.toComoduleHom (Representations.morphism_intertwines e.hom)
  have hg : Function.Bijective g := (Representations.forgetLinear.mapIso e).toLinearEquiv.bijective
  exact ⟨j.comp (g.comp i), hj.comp (hg.comp hi)⟩

end ClassicalFPP.CartanPair
