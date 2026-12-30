import SharedGK.Modules.Basic
import AlgebraicFPP.RealPlaneQuotient
import AlgebraicFPP.RealPlaneCoefficient

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeBD
variable {m : ℕ}
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
attribute [local instance 100] LieRing.ofAssociativeRing
namespace Matrices

open ABPTV CategoryTheory Langlands.HarishChandra
variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]

open SectionFour OrdinaryInduction
variable [R : P.pairCoordinates.Presentation]

/-- Both realizations of the orthogonal planes descend through
epimorphisms of the connected Harish-Chandra pair. -/
theorem IsStandardPlaneSubquotient.of_epi {M : Matrices D (m+1) false}
    {ℓ : Fin (m+1) → ℕ} {W X : GK.{0} R.pair}
    (h : M.IsStandardPlaneSubquotient (R := R) ℓ W) (q : W ⟶ X) (hq : Epi q) :
    M.IsStandardPlaneSubquotient (R := R) ℓ X := by
  rcases h with h | h
  · obtain ⟨B,l,b₀,b₁,l₀,l₁,L,r,N,χ,Z,j,t,hj,hχ,ht,hp,hs,hW⟩ := h
    exact .inl ⟨B,l,b₀,b₁,l₀,l₁,L,r,N,χ,Z,j,t,hj,hχ,ht,hp,hs,hW.of_epi q hq⟩
  · obtain ⟨B,l,b₀,b₁,l₀,l₁,L,r,N,χ,Z,p,c,ψ,t,hT,hχ,hd,ht,hp,hs,hW⟩ := h
    exact .inr ⟨B,l,b₀,b₁,l₀,l₁,L,r,N,χ,Z,p,c,ψ,t,hT,hχ,hd,ht,hp,hs,hW.of_epi q hq⟩

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
