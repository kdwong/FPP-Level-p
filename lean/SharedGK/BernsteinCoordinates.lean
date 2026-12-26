import SharedGK.SameCoordinates
import ClassicalFPP.BernsteinDerived
import ClassicalFPP.LeftDerivedProjection

/-! The balanced tensor product defining Bernstein induction depends only
on the inclusion, adjoint coaction and the homomorphism of compact factors. -/

noncomputable section
open CategoryTheory
namespace ClassicalFPP.PairHecke
open PairCoordinates.Same

universe u
variable {C B ι κ g : Type u} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq ι] [DecidableEq κ] [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  {P P' : PairCoordinates C g} {Q Q' : PairCoordinates B g}
  (e : P.Same P') (f : Q.Same Q')
  (r : PairCoordinates.CompactRestriction P Q)
  (s : PairCoordinates.CompactRestriction P' Q')
  (hc : r.coordinate = s.coordinate) (ht : r.tangent = s.tangent)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (hP' : EnvelopingCoaction.PreservesBracket P'.adjoint)
  (hQ' : EnvelopingCoaction.PreservesBracket Q'.adjoint)

local notation "Ind" => bernsteinFunctor D hD hDfin S hS hSfin r hP hQ
local notation "Ind'" => bernsteinFunctor D hD hDfin S hS hSfin s hP' hQ'

include hc ht in
/-- Identical presentations give the same tensor product, with the same
actions and maps. -/
def bernsteinIdentity : (Ind) ⋙ idFunctor e ≅ idFunctor f ⋙ (Ind') := by
  rcases P with ⟨p, a⟩
  rcases P' with ⟨p', a'⟩
  rcases Q with ⟨q, b⟩
  rcases Q' with ⟨q', b'⟩
  change p = p' at e
  change q = q' at f
  subst p' q'
  rcases r with ⟨c, t, _, _, _⟩
  rcases s with ⟨c', t', _, _, _⟩
  change c = c' at hc
  change t = t' at ht
  subst c' t'
  exact NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ GKModule.hom_ext rfl)

end ClassicalFPP.PairHecke
