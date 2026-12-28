import ClassicalFPP.HermitianTensorCoefficientNaturality
import ClassicalFPP.RelativeHermitianTensorCochains
import ClassicalFPP.RelativePairCoefficients

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Opposite TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.Representations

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
  (T X : Representations.{u} P)

local notation "K" => relativePairComplex H P Q hP hi hB hinc hder
local notation "I" => relativeInducedPair H P Q hP hi hB hinc hder
local notation "F" => relativeInducedConjugationMap H P Q hP hi hB hinc hder hQ γ
local notation "D" => restrictedHermitianDualFunctor γ hB hP
local notation "τ" => relativeTensorHermitianCochainIso H P Q hP hi hB hinc hder hQ γ

/-- The degree map of the actual relative comparison is tensor transposition
preceded by the canonical relative conjugation. -/
theorem relativeTensorHermitianCochainIso_hom_apply (n : ℕ)
    (f : tensorProduct (I n) T hB ⟶ (D).obj (op X)) :
    ((τ) T X).hom.f n f = (tensorRight X hB).map (F n) ≫
      tensorHermitianTranspose γ hB hP (I n) T X f := by
  change ((tensorRight X hB).map (F n) ≫
    tensorHermitianTranspose γ hB hP (I n) T X f) ≫ 𝟙 ((D).obj (op T)) = _
  exact Category.comp_id _

variable (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1)

local notation "RT" => relativePairProjectiveResolutionArbitrary H P Q hP hi hB hinc hder hQ T l hl h₁
local notation "RX" => relativePairProjectiveResolutionArbitrary H P Q hP hi hB hinc hder hQ X l hl h₁

/-- The relative Hermitian cochain comparison is contravariantly natural in
the arbitrary resolved coefficient, using the actual standard resolution maps. -/
theorem relativeTensorHermitianCochainIso_naturality_left {X' : Representations.{u} P} (a : X' ⟶ X) :
    linearYonedaObjPostcomp (R := ℤ) (RT).complex ((D).map a.op) ≫ ((τ) T X').hom =
      ((τ) T X).hom ≫ linearYonedaObjPrecomp (R := ℤ)
        (relativePairArbitraryResolutionHom H P Q hP hi hB hinc hder hQ X' a l hl h₁).hom
          ((D).obj (op T)) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  change ((τ) T X').hom.f n (f ≫ (D).map a.op) =
    tensorRightFactorMap hB ((K).X n) a ≫ ((τ) T X).hom.f n f
  have ht := tensorHermitianTranspose_postcompose γ hB hP (I n) T X a f
  have hn := (tensorRightFactorNatTrans hB a).naturality (F n)
  calc
    _ = (tensorRight X' hB).map (F n) ≫
        tensorHermitianTranspose γ hB hP (I n) T X' (f ≫ (D).map a.op) :=
      relativeTensorHermitianCochainIso_hom_apply H P Q hP hi hB hinc hder hQ γ T X' n _
    _ = (tensorRight X' hB).map (F n) ≫
        (tensorRightFactorMap hB (conjugateModule (I n) γ hB) a ≫
          tensorHermitianTranspose γ hB hP (I n) T X f) :=
      congrArg ((tensorRight X' hB).map (F n) ≫ ·) ht
    _ = tensorRightFactorMap hB (I n) a ≫ ((tensorRight X hB).map (F n) ≫
        tensorHermitianTranspose γ hB hP (I n) T X f) :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (fun b ↦ b ≫ tensorHermitianTranspose γ hB hP (I n) T X f) hn).trans
          (Category.assoc _ _ _))
    _ = _ := congrArg (tensorRightFactorMap hB (I n) a ≫ ·)
      (relativeTensorHermitianCochainIso_hom_apply H P Q hP hi hB hinc hder hQ γ T X n f).symm

/-- The relative Hermitian comparison is contravariantly natural in the first
coefficient, with its rational Hermitian dual on the target. -/
theorem relativeTensorHermitianCochainIso_naturality_right {T' : Representations.{u} P} (a : T' ⟶ T) :
    linearYonedaObjPrecomp (R := ℤ)
        (relativePairArbitraryResolutionHom H P Q hP hi hB hinc hder hQ T' a l hl h₁).hom
          ((D).obj (op X)) ≫ ((τ) T' X).hom =
      ((τ) T X).hom ≫ linearYonedaObjPostcomp (R := ℤ) (RX).complex ((D).map a.op) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  change ((τ) T' X).hom.f n (tensorRightFactorMap hB ((K).X n) a ≫ f) =
    ((τ) T X).hom.f n f ≫ (D).map a.op
  have ht := tensorHermitianTranspose_precompose_factor γ hB hP (I n) T X a f
  calc
    _ = (tensorRight X hB).map (F n) ≫ tensorHermitianTranspose γ hB hP (I n) T' X
        (tensorRightFactorMap hB (I n) a ≫ f) :=
      relativeTensorHermitianCochainIso_hom_apply H P Q hP hi hB hinc hder hQ γ T' X n _
    _ = (tensorRight X hB).map (F n) ≫
        (tensorHermitianTranspose γ hB hP (I n) T X f ≫ (D).map a.op) :=
      congrArg ((tensorRight X hB).map (F n) ≫ ·) ht
    _ = ((tensorRight X hB).map (F n) ≫
        tensorHermitianTranspose γ hB hP (I n) T X f) ≫ (D).map a.op := (Category.assoc _ _ _).symm
    _ = _ := congrArg (· ≫ (D).map a.op)
      (relativeTensorHermitianCochainIso_hom_apply H P Q hP hi hB hinc hder hQ γ T X n f).symm

end ClassicalFPP.LieCochain
