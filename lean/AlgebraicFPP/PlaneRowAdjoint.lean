import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneAlongDerivative
import AlgebraicFPP.PlaneRowConjugation

/-! Infinitesimal and adjoint actions on the paired rows. -/
noncomputable section
open Module Matrix LieAlgebra
open scoped Classical Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSeven.PlaneEnd
attribute [local instance 100] LieRing.ofAssociativeRing

variable {J ι : Type} [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
    {Q : Matrix J J ℂ}


open PlaneRotation RationalComodule
variable {A B C g y : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [CommRing C] [HopfAlgebra ℂ C] [LieRing g] [LieAlgebra ℂ g] [LieRing y] [LieAlgebra ℂ y]
local notation "Gp" D:arg => WithConv (D →ₐ[ℂ] ℂ)
local notation "pt" f:arg => pointPullback (F := ℂ) f

structure ColumnAction (P : GKCoordinates A g) (L : g →ₗ⁅ℂ⁆ Matrix ι ι ℂ)
    (c : TauCeti.Comodule ℂ A (ι → ℂ)) : Prop where
  tangent : ∀ D, deriv c D = L (P.inclusion D)
  adjoint : ∀ k : Gp A, ∀ X,
    L (atPoint k.ofConv P.adjoint X) = array c k * L X * (array c k)ᵀ

namespace PairedFrame
variable (P : PairedFrame Q ι)
    {N : GKCoordinates A g} {U : GKCoordinates B y}
    {L : g →ₗ⁅ℂ⁆ Matrix ι ι ℂ} {M : y →ₗ⁅ℂ⁆ Matrix J J ℂ}
    {c : TauCeti.Comodule ℂ A (ι → ℂ)} {d : TauCeti.Comodule ℂ B (J → ℂ)}
    (hN : ColumnAction N L c) (hU : ColumnAction U M d)
    (w : A →ₐc[ℂ] C) (b : B →ₐc[ℂ] C)
    (u : g →ₗ⁅ℂ⁆ y) (hi : Function.Injective M)
    (he : ∀ X, M (u X) = P.frame.gl (L X))
    (h : ∀ z : WithConv (C →ₐ[ℂ] ℂ), array d (pointPullback b z) = P.along (array c (pointPullback w z)))

include hN hU he hi h in
theorem row_tangent (hs : AlgebraicPointsSeparate C)
    (hskew : ∀ D, (deriv c D)ᵀ = -deriv c D) (D : AlgebraicGroupLieAlgebra ℂ C) :
    U.inclusion (coordinateTangentMap b D) = u (N.inclusion (coordinateTangentMap w D)) := by
  have ht := P.derivative_of_along hs (corestrictRationalComodule b.toCoalgHom d)
    (corestrictRationalComodule w.toCoalgHom c) (fun z ↦ by rw [array_pull,array_pull,h]) D
  apply hi
  rw [he,← hU.tangent,← hN.tangent,P.skew _ (hskew _)]
  rwa [deriv_pull,deriv_pull] at ht

include hN hU he hi h in
theorem row_adjoint (z : Gp C) (X : g) :
    atPoint ((pt b) z).ofConv U.adjoint (u X) = u (atPoint ((pt w) z).ofConv N.adjoint X) := by
  apply hi
  rw [hU.adjoint,he,he,hN.adjoint,h]
  exact P.conjugate _ _ (P.alongE _) (P.alongT _) _

#print axioms row_tangent
#print axioms row_adjoint
end PairedFrame
end ClassicalFPP.OrdinaryGrading
