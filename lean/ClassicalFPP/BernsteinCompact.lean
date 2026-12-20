import ClassicalFPP.BernsteinTensor
import ClassicalFPP.PairHeckeModule

noncomputable section

open scoped DirectSum

namespace ClassicalFPP.PairHecke

variable {C B ι κ g : Type*} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq ι] [DecidableEq κ] [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  {P : AlgebraicPair C g} {Q : AlgebraicPair B g} (r : AlgebraicPair.CompactRestriction P Q)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (X : PairModule Q)

/-- The Bernstein tensor product with its rational compact action. -/
@[instance_reducible] def bernsteinCoaction :
    TauCeti.Comodule ℂ C (bernsteinCarrier D hD hDfin S hS hSfin r hP hQ X) :=
  compactCoaction D hD hDfin P hP (bernsteinAction D hD hDfin S hS hSfin r hP hQ X)
    (bernstein_localUnit D hD hDfin S hS hSfin r hP hQ X)

/-- Bernstein induction as a module for the larger algebraic pair. -/
def bernsteinPairModule : PairModule P :=
  recoverPairModule D hD hDfin P hP (bernsteinAction D hD hDfin S hS hSfin r hP hQ X)
    (bernstein_localUnit D hD hDfin S hS hSfin r hP hQ X)

variable {Y : PairModule Q}

theorem bernsteinMap_pairIntertwines (f : X.V →ₗ[ℂ] Y.V) (hf : X.Intertwines Y f) :
    (bernsteinPairModule D hD hDfin S hS hSfin r hP hQ X).Intertwines
      (bernsteinPairModule D hD hDfin S hS hSfin r hP hQ Y)
      (bernsteinMap D hD hDfin S hS hSfin r hP hQ X f hf) :=
  recoverPairModule_intertwines D hD hDfin P hP
    (bernsteinAction D hD hDfin S hS hSfin r hP hQ X)
    (bernstein_localUnit D hD hDfin S hS hSfin r hP hQ X)
    (bernsteinAction D hD hDfin S hS hSfin r hP hQ Y)
    (bernstein_localUnit D hD hDfin S hS hSfin r hP hQ Y)
    _ (fun k v ↦ LinearMap.congr_fun
      (bernsteinMap_intertwines D hD hDfin S hS hSfin r hP hQ X f hf k) v)


end ClassicalFPP.PairHecke

