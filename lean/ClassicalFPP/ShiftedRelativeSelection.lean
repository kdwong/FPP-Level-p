import ClassicalFPP.SectionFourTrivialIntermediateComparison

/-! Transporting a selected relative operator by compact identifications. -/

noncomputable section
open CategoryTheory
open ClassicalFPP.RationalComodule
set_option autoImplicit false

namespace ClassicalFPP.SectionFour

variable {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B l} [Q.Presentation]

/-- First project in the inducing Levi, then compare parabolics.
If the four restrictions respect the compact shifts and the two
ambient factors commute with them, the shifted ambient product
restricts to the shifted relative product. -/
theorem selected_relative_shift
    (X Y X' Y' : Representations.{0} P) (U V U' V' : Representations.{0} Q)
    (p : X ⟶ X) (p' : X' ⟶ X') (b : U ⟶ U)
    (a : X ⟶ Y) (a' : X' ⟶ Y') (M : U ⟶ V) (M' : U' ⟶ V')
    (R : X.V →ₗ[ℂ] U.V) (S : Y.V →ₗ[ℂ] V.V)
    (R' : X'.V →ₗ[ℂ] U'.V) (S' : Y'.V →ₗ[ℂ] V'.V)
    (E : (pointRepresentation X.coaction).Equiv (pointRepresentation X'.coaction))
    (F : (pointRepresentation Y.coaction).Equiv (pointRepresentation Y'.coaction))
    (G : (pointRepresentation U.coaction).Equiv (pointRepresentation U'.coaction))
    (H : (pointRepresentation V.coaction).Equiv (pointRepresentation V'.coaction))
    (hp : IntertwinesCompactShifts X X X' X' p p' E E)
    (ha : IntertwinesCompactShifts X Y X' Y' a a' E F)
    (hR : ∀ x, R' (E x) = G (R x)) (hS : ∀ y, S' (F y) = H (S y))
    (hb : RestrictsToOperator X X U U p b R R)
    (hM : RestrictsToOperator X Y U V a M R S)
    (hM' : IntertwinesCompactShifts U V U' V' (b ≫ M) M' G H) :
    RestrictsToOperator X' Y' U' V' (p' ≫ a') M' R' S' := by
  intro y
  obtain ⟨x, rfl⟩ := E.toLinearEquiv.surjective y
  change S' (Representations.linearMap a' (Representations.linearMap p' (E x))) =
    Representations.linearMap M' (R' (E x))
  rw [hp x, ha _, hS, hM _, hb _, hR, hM' _]
  rfl

end ClassicalFPP.SectionFour
