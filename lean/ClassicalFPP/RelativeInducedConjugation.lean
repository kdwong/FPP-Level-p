import ClassicalFPP.RelativePairConjugation
import ClassicalFPP.RelativePairComplex
import ClassicalFPP.RationalInductionLift
import ClassicalFPP.PairHermitianTensorEquiv

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.Representations Langlands.RealCoveringGroups

namespace ClassicalFPP.LieCochain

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

local notation "Z" => relativeExteriorGKModule H P Q hP hi hB hinc hder
local notation "I" => relativeInducedPair H P Q hP hi hB hinc hder
local notation "C" => conjugateFunctor γ hB
local notation "c" => relativeExteriorConjugation H P Q γ hinc hQ
private abbrev relativeGenerator (n : ℕ) : (Z n).V →ₗ[ℂ] (I n).V :=
  compactLieInducedGenerator H (Z n).action

private abbrev conjugateOf (n : ℕ) := ConjugateSpace.of (I n).V

local notation "j" => relativeGenerator H P Q hP hi hB hinc hder
local notation "e" => conjugateOf H P Q hP hi hB hinc hder

private def conjugateRelativeGenerator (n : ℕ) : (Z n).V →ₗ[ℂ] ((C).obj (I n)).V :=
  (e n).toLinearMap.comp ((j n).comp (c n).toLinearMap)

private theorem relativeGenerator_atPoint (n : ℕ) (p : B →ₐ[ℂ] ℂ) (w : (Z n).V) :
    (j n) (atPoint p (Z n).coaction w) = atPoint p (I n).coaction ((j n) w) := by
  rw [relativeInducedPair_coaction]
  exact (atPoint_natural p (j n)
    (RationalInduction.generator_rational H (Z n).action P.adjoint hP Q.adjoint
      (Z n).coaction hi (RationalInduction.inducing_covariance H Q (Z n))) w).symm

private theorem conjugateRelativeGenerator_colinear (n : ℕ) :
    (conjugateRelativeGenerator H P Q hP hi hB hinc hder hQ γ n).rTensor B ∘ₗ (Z n).coact =
      ((C).obj (I n)).coact ∘ₗ
        conjugateRelativeGenerator H P Q hP hi hB hinc hder hQ γ n := by
  apply colinear_of_algebraicPoints hB
  intro p w
  change (e n) ((j n) ((c n) (atPoint p (Z n).coaction w))) =
    atPoint p (conjugateModule (I n) γ hB).coaction ((e n) ((j n) ((c n) w)))
  rw [conjugateModule_coaction]
  have h : (c n) (atPoint p (Z n).coaction w) =
      atPoint (γ.coordinate.point (toConv p)).ofConv (Z n).coaction ((c n) w) := by
    rw [relativeExterior_coaction]
    exact relativeExteriorConjugation_atPoint H P Q γ hinc hQ hi hB n (toConv p) w
  exact (congrArg (fun v ↦ (e n) ((j n) v)) h).trans
      ((congrArg (e n) (relativeGenerator_atPoint H P Q hP hi hB hinc hder n
        (γ.coordinate.point (toConv p)).ofConv ((c n) w))).trans
          (conjugateCoaction_atPoint γ.coordinate (I n).coaction hB (toConv p)
            ((j n) ((c n) w))).symm)

/-- The real conjugation on the standard relative induced term, as a linear
morphism to the conjugate joint module. -/
def relativeInducedConjugationMap (n : ℕ) : I n ⟶ (C).obj (I n) := by
  letI := (Z n).coaction
  letI := ((C).obj (I n)).coaction
  exact (RationalInduction.pairInducedHomEquiv H P Q (Z n) hP hi hinc hder
    ((C).obj (I n)) hQ).symm
      ⟨conjugateRelativeGenerator H P Q hP hi hB hinc hder hQ γ n,
        conjugateRelativeGenerator_colinear H P Q hP hi hB hinc hder hQ γ n⟩

theorem relativeInducedConjugationMap_generator (n : ℕ) (w : (Z n).V) :
    linearMap (relativeInducedConjugationMap H P Q hP hi hB hinc hder hQ γ n) ((j n) w) =
      (e n) ((j n) ((c n) w)) := by
  letI := (Z n).coaction
  letI := ((C).obj (I n)).coaction
  exact DFunLike.congr_fun
    ((RationalInduction.pairInducedHomEquiv H P Q (Z n) hP hi hinc hder
      ((C).obj (I n)) hQ).apply_symm_apply
        ⟨conjugateRelativeGenerator H P Q hP hi hB hinc hder hQ γ n,
          conjugateRelativeGenerator_colinear H P Q hP hi hB hinc hder hQ γ n⟩) w

local notation "F" => relativeInducedConjugationMap H P Q hP hi hB hinc hder hQ γ

/-- Applying the real conjugation twice gives the canonical double conjugation. -/
theorem relativeInducedConjugationMap_twice (n : ℕ) :
    F n ≫ (C).map (F n) = (conjugatePairDoubleIso γ hB (I n)).hom := by
  apply RationalInduction.pairInduced_hom_ext H P Q (Z n) hP hi hinc hder
  intro w
  let e' := ConjugateSpace.of (ConjugateSpace (I n).V)
  change linearMap ((C).map (F n)) (linearMap (F n) ((j n) w)) = _
  calc
    _ = linearMap ((C).map (F n)) ((e n) ((j n) ((c n) w))) :=
      congrArg (linearMap ((C).map (F n)))
        (relativeInducedConjugationMap_generator H P Q hP hi hB hinc hder hQ γ n w)
    _ = e' (linearMap (F n) ((j n) ((c n) w))) :=
      conjugatePairMap_apply γ hB (F n) ((j n) ((c n) w))
    _ = e' ((e n) ((j n) ((c n) ((c n) w)))) :=
      congrArg e' (relativeInducedConjugationMap_generator H P Q hP hi hB hinc hder hQ γ n ((c n) w))
    _ = e' ((e n) ((j n) w)) := congrArg (fun z ↦ e' ((e n) ((j n) z)))
      (relativeExteriorConjugation_involutive H P Q γ hinc hQ n w)
    _ = _ := (conjugatePairDoubleIso_hom_apply γ hB (I n) ((j n) w)).symm

/-- Conjugation identifies each standard relative term with its conjugate joint module. -/
def relativeInducedConjugationIso (n : ℕ) : I n ≅ (C).obj (I n) := by
  refine isoOfBijective (F n) ⟨?_, ?_⟩
  · intro a b hab
    have h := congrArg (fun z ↦ linearMap ((C).map (F n)) z) hab
    have ht := relativeInducedConjugationMap_twice H P Q hP hi hB hinc hder hQ γ n
    have ha := congrArg (fun f ↦ linearMap f a) ht
    have hb := congrArg (fun f ↦ linearMap f b) ht
    change linearMap (F n ≫ (C).map (F n)) a =
      linearMap (F n ≫ (C).map (F n)) b at h
    exact (e n).injective ((ConjugateSpace.of (ConjugateSpace (I n).V)).injective
      (ha.symm.trans (h.trans hb)))
  · intro y
    obtain ⟨x, rfl⟩ := (e n).surjective y
    let z := (e n).symm (linearMap (F n) x)
    refine ⟨z, ?_⟩
    have h := congrArg (fun f ↦ linearMap f x)
      (relativeInducedConjugationMap_twice H P Q hP hi hB hinc hder hQ γ n)
    change linearMap ((C).map (F n)) (linearMap (F n) x) =
      ConjugateSpace.of (ConjugateSpace (I n).V) ((e n) x) at h
    have hz : linearMap (F n) x = (e n) z := ((e n).apply_symm_apply _).symm
    have h' := (congrArg (linearMap ((C).map (F n))) hz).symm.trans h
    exact (ConjugateSpace.of (ConjugateSpace (I n).V)).injective
      ((conjugatePairMap_apply γ hB (F n) z).symm.trans h')

end ClassicalFPP.LieCochain
