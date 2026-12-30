import ClassicalFPP.SectionFourTrivialCompactFactorConstancy
import ClassicalFPP.SectionFourTrivialAllPointMorphisms

noncomputable section

open CategoryTheory Representation TauCeti.Comodule
open ClassicalFPP.RationalComodule

set_option autoImplicit false

namespace ClassicalFPP.SectionFour

variable {B C g l : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing C] [HopfAlgebra ℂ C]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates B g} [P.Presentation] {Q : GKCoordinates C l} [Q.Presentation]

/-- Compatibility of the algebraic operators with restriction to the Levi. -/
def RestrictsToOperator (X Y : Representations.{0} P) (U V : Representations.{0} Q)
    (A : X ⟶ Y) (M : U ⟶ V) (R : X.V →ₗ[ℂ] U.V) (S : Y.V →ₗ[ℂ] V.V) : Prop :=
  ∀ u, S (Representations.linearMap A u) = Representations.linearMap M (R u)

/-- Equality of two operators after the indicated compact identifications. -/
def IntertwinesCompactShifts (X Y X' Y' : Representations.{0} P) (A : X ⟶ Y) (A' : X' ⟶ Y')
    (E : (pointRepresentation X.coaction).Equiv (pointRepresentation X'.coaction)) (F : (pointRepresentation Y.coaction).Equiv (pointRepresentation Y'.coaction)) : Prop :=
  ∀ u, Representations.linearMap A' (E u) = F (Representations.linearMap A u)

/-- If the source restrictions commute with the compact identifications,
the corresponding assertion for the ambient operator follows from the
one on the Levi by separation of the target evaluation. -/
theorem intertwinesCompactShifts_of_restriction
    (X Y X' Y' : Representations.{0} P) (U V U' V' : Representations.{0} Q)
    (A : X ⟶ Y) (A' : X' ⟶ Y') (M : U ⟶ V) (M' : U' ⟶ V')
    (R : X.V →ₗ[ℂ] U.V) (S : Y.V →ₗ[ℂ] V.V)
    (R' : X'.V →ₗ[ℂ] U'.V) (S' : Y'.V →ₗ[ℂ] V'.V)
    (E : (pointRepresentation X.coaction).Equiv (pointRepresentation X'.coaction)) (F : (pointRepresentation Y.coaction).Equiv (pointRepresentation Y'.coaction))
    (G : (pointRepresentation U.coaction).Equiv (pointRepresentation U'.coaction)) (H : (pointRepresentation V.coaction).Equiv (pointRepresentation V'.coaction))
    {D : Type} [AddCommGroup D] [Module ℂ D]
    (ε : Y.V →ₗ[ℂ] D) (ε' : Y'.V →ₗ[ℂ] D) (η : V.V →ₗ[ℂ] D) (η' : V'.V →ₗ[ℂ] D)
    (hS : ∀ y, η (S y) = ε y) (hS' : ∀ y, η' (S' y) = ε' y)
    (hF : ∀ y, ε' (F y) = ε y) (hH : ∀ y, η' (H y) = η y)
    (hsep : ∀ y, (∀ k : WithConv (B →ₐ[ℂ] ℂ), ε' (atPoint k.ofConv Y'.coaction y) = 0) → y = 0)
    (hR : ∀ u, R' (E u) = G (R u))
    (hA : RestrictsToOperator X Y U V A M R S)
    (hA' : RestrictsToOperator X' Y' U' V' A' M' R' S')
    (hM : IntertwinesCompactShifts U V U' V' M M' G H) :
    IntertwinesCompactShifts X Y X' Y' A A' E F := by
  let L := (restrictMorphismToAllPoints A').comp E.toIntertwiningMap
  let L' := F.toIntertwiningMap.comp (restrictMorphismToAllPoints A)
  have hev (u : X.V) : ε' (L u) = ε' (L' u) := by
    change ε' (Representations.linearMap A' (E u)) = ε' (F (Representations.linearMap A u))
    rw [← hS', hA' (E u), hR, hM (R u), hH, ← hA u, hS, hF]
  have h := compactIntertwiner_eq_of_orbit_separating_evaluation
    (pointRepresentation X.coaction) (pointRepresentation Y'.coaction) ε' hsep L L' hev
  exact fun u ↦ DFunLike.congr_fun h u

/-- A compact identification at the initial parameter is the identity
when it leaves the separating inducing evaluation unchanged. -/
theorem compactEquiv_apply_eq_self_of_evaluation (X : Representations.{0} P)
    {D : Type} [AddCommGroup D] [Module ℂ D] (ev : X.V →ₗ[ℂ] D)
    (hsep : ∀ u, (∀ k : WithConv (B →ₐ[ℂ] ℂ), ev (atPoint k.ofConv X.coaction u) = 0) → u = 0)
    (E : (pointRepresentation X.coaction).Equiv (pointRepresentation X.coaction)) (hEval : ∀ u, ev (E u) = ev u) :
    ∀ u, E u = u := by
  have h := compactIntertwiner_eq_of_orbit_separating_evaluation (pointRepresentation X.coaction) (pointRepresentation X.coaction) ev hsep
    E.toIntertwiningMap (IntertwiningMap.id (pointRepresentation X.coaction)) hEval
  exact fun u ↦ DFunLike.congr_fun h u

end ClassicalFPP.SectionFour
