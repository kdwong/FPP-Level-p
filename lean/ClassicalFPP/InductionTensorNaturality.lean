import ClassicalFPP.RationalInductionTensorRelation

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.RationalInduction

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [P.Presentation] (Q : GKCoordinates B H) [Q.Presentation]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact =
    P.adjoint.coact.comp H.incl.toLinearMap)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)
  (hB : AlgebraicPointsSeparate B) (T : Representations.{u} P)

local notation "I" => lieInductionFunctor H P Q hP hi hinc hder
local notation "R" => restrictLieFunctor H.incl hinc hi
local notation "e" X => pairInducedTensorIso H P Q hP hi hinc hder hB X T
local notation "F" => tensorRight ((R).obj T) hB
local notation "G" => tensorRight T hB

/-- The tensor comparison for enveloping induction is natural in the
inducing representation. -/
theorem pairInducedTensorIso_naturality_left {X Y : Representations.{u} Q} (p : X ⟶ Y) :
    (I).map ((F).map p) ≫ (e Y).hom = (e X).hom ≫ (G).map ((I).map p) := by
  apply pairInduced_hom_ext H P Q ((F).obj X) hP hi hinc hder ((G).obj ((I).obj Y))
  let j := compactLieInducedGenerator H ((F).obj X).action
  let f := (I).map ((F).map p) ≫ (e Y).hom
  let k := (e X).hom ≫ (G).map ((I).map p)
  have h : (linearMap f).comp j = (linearMap k).comp j := by
    apply TensorProduct.ext'
    intro x t
    change linearMap (e Y).hom (linearMap ((I).map ((F).map p)) (j (x ⊗ₜ[ℂ] t))) =
      linearMap ((G).map ((I).map p)) (linearMap (e X).hom (j (x ⊗ₜ[ℂ] t)))
    rw [lieInduction_map_generator H P Q hP hi hinc hder]
    change linearMap (e Y).hom (compactLieInducedGenerator H ((F).obj Y).action
      (linearMap p x ⊗ₜ[ℂ] t)) =
        linearMap ((G).map ((I).map p)) (linearMap (e X).hom (j (x ⊗ₜ[ℂ] t)))
    change linearMap (pairInducedTensorHom H P Q hP hi hinc hder hB Y T) _ =
      linearMap ((G).map ((I).map p)) (linearMap (pairInducedTensorHom H P Q hP hi hinc hder hB X T) _)
    rw [pairInducedTensorHom_generator, pairInducedTensorHom_generator]
    change compactLieInducedGenerator H Y.action (linearMap p x) ⊗ₜ[ℂ] t =
      linearMap ((I).map p) (compactLieInducedGenerator H X.action x) ⊗ₜ[ℂ] t
    rw [lieInduction_map_generator]
  exact LinearMap.congr_fun h

end ClassicalFPP.RationalInduction
