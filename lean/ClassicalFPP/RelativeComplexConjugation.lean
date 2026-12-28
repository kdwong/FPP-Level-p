import ClassicalFPP.RelativeInducedConjugation
import ClassicalFPP.LieCochainConjugation
import ClassicalFPP.RelativePairCohomology

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.Representations Langlands.RealCoveringGroups

namespace ClassicalFPP.LieCochain

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [FiniteDimensional ℂ g]
  (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [P.Presentation] (Q : GKCoordinates B H) [Q.Presentation]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact = P.adjoint.coact.comp H.incl.toLinearMap)
  (hB : AlgebraicPointsSeparate B)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)
  (hQ : Function.Surjective Q.inclusion) (γ : PairConjugation P)

local notation "I" => relativeInducedPair H P Q hP hi hB hinc hder
local notation "C" => conjugateFunctor γ hB
local notation "F" => relativeInducedConjugationMap H P Q hP hi hB hinc hder hQ γ
local notation "b" => relativePairBoundary H P Q hP hi hB hinc hder
local notation "a" => relativePairCochain H P Q hP hi hB hinc hder

private theorem relativeConjugateCochain (n : ℕ) (v : Fin n → g) :
    (a) (F n) v = ConjugateSpace.of (I n).V ((a) (𝟙 (I n)) (fun i ↦ γ.lie (v i))) := by
  rw [relativePairCochain_apply, relativePairCochain_apply]
  let Z := relativeExteriorGKModule H P Q hP hi hB hinc hder n
  let j := compactLieInducedGenerator H Z.action
  let e := ConjugateSpace.of (I n).V
  change linearMap (F n) (j (exteriorPower.ιMulti ℂ n (fun i ↦ H.toSubmodule.mkQ (v i)))) =
    e (j (exteriorPower.ιMulti ℂ n (fun i ↦ H.toSubmodule.mkQ (γ.lie (v i)))))
  exact (relativeInducedConjugationMap_generator H P Q hP hi hB hinc hder hQ γ n _).trans
    (congrArg (fun z ↦ e (j z)) (relativeExteriorConjugation_ιMulti H P Q γ hinc hQ n v))

/-- Real conjugation commutes with the actual standard relative differential. -/
theorem relativeInducedConjugationMap_boundary (n : ℕ) :
    F (n + 1) ≫ (C).map (b n) = b n ≫ F n := by
  apply (relativePairCochainEquiv H P Q hP hi hB hinc hder ((C).obj (I n)) hQ (n + 1)).injective
  apply Subtype.ext
  rw [relativePairCochainEquiv_val, relativePairCochainEquiv_val, relativePairCochain_boundary]
  apply AlternatingMap.ext
  intro v
  have hv := differential_conjugate_natural_on
    ((C).obj (I n)).action.toLinearMap (LieAlgebra.ad ℂ g).toLinearMap
    (I n).action.toLinearMap (LieAlgebra.ad ℂ g).toLinearMap
    (fun x y ↦ (lie_skew y x).symm) (fun x y ↦ (lie_skew y x).symm)
    γ.lie.toLinearMap (ConjugateSpace.of (I n).V).toLinearMap γ.bracket
    ((a) (𝟙 (I n))) ((a) (F n))
    (relativeConjugateCochain H P Q hP hi hB hinc hder hQ γ n)
    (fun x w ↦ (conjugateModule_action_apply γ hB (I n) x
      ((a) (𝟙 (I n)) (fun i ↦ γ.lie (w i)))).symm) v
  have hd := congrArg
    (fun f : Cochain g (I n).V (n + 1) ↦ ConjugateSpace.of (I n).V (f (fun i ↦ γ.lie (v i))))
    (relativePairCochain_boundary H P Q hP hi hB hinc hder (𝟙 (I n)))
  simp only [Category.comp_id] at hd
  have hv' := hd.trans hv
  rw [relativePairCochain_apply] at hv'
  rw [relativePairCochain_apply]
  let Z := relativeExteriorGKModule H P Q hP hi hB hinc hder (n + 1)
  let j := compactLieInducedGenerator H Z.action
  let w := exteriorPower.ιMulti ℂ (n + 1) (fun i ↦ H.toSubmodule.mkQ (v i))
  let c := relativeExteriorConjugation H P Q γ hinc hQ (n + 1)
  change linearMap ((C).map (b n)) (linearMap (F (n + 1)) (j w)) = _
  calc
    _ = linearMap ((C).map (b n)) (ConjugateSpace.of (I (n + 1)).V (j (c w))) :=
      congrArg (linearMap ((C).map (b n)))
        (relativeInducedConjugationMap_generator H P Q hP hi hB hinc hder hQ γ (n + 1) w)
    _ = ConjugateSpace.of (I n).V (linearMap (b n) (j (c w))) :=
      conjugatePairMap_apply γ hB (b n) (j (c w))
    _ = ConjugateSpace.of (I n).V (linearMap (b n)
        (j (exteriorPower.ιMulti ℂ (n + 1) (fun i ↦ H.toSubmodule.mkQ (γ.lie (v i)))))) :=
      congrArg (fun z ↦ ConjugateSpace.of (I n).V (linearMap (b n) (j z)))
        (relativeExteriorConjugation_ιMulti H P Q γ hinc hQ (n + 1) v)
    _ = _ := hv'

local notation "K" => relativePairComplex H P Q hP hi hB hinc hder

/-- The standard relative complex is canonically isomorphic to its conjugate complex. -/
def relativePairConjugationChainIso : (K) ≅
    ((C).mapHomologicalComplex (ComplexShape.down ℕ)).obj (K) := by
  refine HomologicalComplex.Hom.isoOfComponents
    (relativeInducedConjugationIso H P Q hP hi hB hinc hder hQ γ) ?_
  intro i j hij
  simp only [ComplexShape.down_Rel] at hij
  subst i
  change F (j + 1) ≫ (C).map ((K).d (j + 1) j) = (K).d (j + 1) j ≫ F j
  have hd : (K).d (j + 1) j = b j := ChainComplex.of_d (I) (b) j
  exact (congrArg (fun d ↦ F (j + 1) ≫ (C).map d) hd).trans
    ((relativeInducedConjugationMap_boundary H P Q hP hi hB hinc hder hQ γ j).trans
      (congrArg (fun d ↦ d ≫ F j) hd).symm)

end ClassicalFPP.LieCochain
