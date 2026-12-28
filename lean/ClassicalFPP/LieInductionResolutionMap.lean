import ClassicalFPP.AdjunctionChainMap
import ClassicalFPP.LieInductionShapiro

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule

namespace ClassicalFPP.RationalInduction

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [P.Presentation] (Q : GKCoordinates B H) [Q.Presentation]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact = P.adjoint.coact.comp H.incl.toLinearMap)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (d : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B d) x = ⁅P.inclusion d, x⁆)

local notation "Ind" => lieInductionFunctor H P Q hP hi hinc hder
local notation "Res" => restrictLieFunctor H.incl hinc hi
local notation "adj" => lieInductionAdjunction H P Q hP hi hinc hder
local notation "σ" => ComplexShape.down ℕ

local instance : (Ind).Additive := (adj).left_adjoint_additive

variable (J : ChainComplex (Representations.{u} Q) ℕ) (K : ChainComplex (Representations.{u} P) ℕ)
  (ψ : J ⟶ ((restrictLieFunctor H.incl hinc hi).mapHomologicalComplex (ComplexShape.down ℕ)).obj K)

/-- Extend the prescribed chain comparison by the actual algebraic
induction--restriction adjunction. -/
def lieInductionResolutionMap
    (ψ : J ⟶ ((restrictLieFunctor H.incl hinc hi).mapHomologicalComplex (ComplexShape.down ℕ)).obj K) :
    ((Ind).mapHomologicalComplex (σ)).obj J ⟶ K := by
  exact ClassicalFPP.adjointChainMap (adj) J K ψ

local notation "φ" => lieInductionResolutionMap H P Q hP hi hinc hder J K ψ

/-- The extension evaluates on the original inducing generators. -/
theorem lieInductionResolutionMap_generator (n : ℕ) (v : (J.X n).V) :
    linearMap ((φ).f n) (compactLieInducedGenerator H (J.X n).action v) =
      linearMap (ψ.f n) v := by
  have he : (adj).homEquiv (J.X n) (K.X n) ((φ).f n) = ψ.f n :=
    ((adj).homEquiv (J.X n) (K.X n)).apply_symm_apply (ψ.f n)
  have hE : (adj).homEquiv (J.X n) (K.X n) =
      lieInducedHomEquiv H P Q hP hi hinc hder (J.X n) (K.X n) := by
    simp only [lieInductionAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  rw [hE] at he
  exact congrArg (fun f ↦ linearMap f v) he

/-- Augmentation over the actual coefficient unit gives a lift of the
identity on the induced module. -/
theorem lieInductionResolutionMap_augmentation {Z : Representations.{u} Q}
    (p : J.X 0 ⟶ Z) (q : K.X 0 ⟶ (Ind).obj Z)
    (hψ : ψ.f 0 ≫ (Res).map q = p ≫ (adj).unit.app Z) :
    (φ).f 0 ≫ q = (Ind).map p :=
  adjointChainMap_augmentation (adj) J K ψ p q hψ

end ClassicalFPP.RationalInduction
