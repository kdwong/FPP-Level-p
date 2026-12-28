import ClassicalFPP.RelativeComplexConjugation
import ClassicalFPP.HermitianTensorCochains

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.Representations Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate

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
local notation "DX" => restrictedHermitianDual X γ hB hP
local notation "DT" => restrictedHermitianDual T γ hB hP
local notation "FX" => tensorRight X hB
local notation "FT" => tensorRight T hB
local notation "KT" => Functor.obj (Functor.mapHomologicalComplex
  (tensorRight T hB) (ComplexShape.down ℕ)) (K)
local notation "KX" => Functor.obj (Functor.mapHomologicalComplex
  (tensorRight X hB) (ComplexShape.down ℕ)) (K)

private def relativeTensorTransposeAddEquiv (n : ℕ) :
    ((FT).obj (I n) ⟶ DX) ≃+ ((FX).obj (I n) ⟶ DT) :=
  (tensorHermitianTransposeAddEquiv γ hB hP (I n) T X).trans
    (Linear.homCongr ℂ
      ((FX).mapIso (relativeInducedConjugationIso H P Q hP hi hB hinc hder hQ γ n)).symm
      (Iso.refl (DT))).toAddEquiv

private theorem relativeTensorTransposeAddEquiv_apply (n : ℕ)
    (f : (FT).obj (I n) ⟶ DX) :
    relativeTensorTransposeAddEquiv H P Q hP hi hB hinc hder hQ γ T X n f =
      (FX).map (F n) ≫ tensorHermitianTranspose γ hB hP (I n) T X f := by
  change ((FX).map (F n) ≫ tensorHermitianTranspose γ hB hP (I n) T X f) ≫ 𝟙 (DT) = _
  exact Category.comp_id _

/-- Hermitian transposition on the actual standard relative tensor Hom complexes,
with arbitrary algebraic coefficient modules. -/
def relativeTensorHermitianCochainIso :
    ChainComplex.linearYonedaObj (KT) ℤ (DX) ≅ ChainComplex.linearYonedaObj (KX) ℤ (DT) := by
  refine HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (relativeTensorTransposeAddEquiv H P Q hP hi hB hinc hder hQ γ T X n).toIntLinearEquiv.toModuleIso) ?_
  intro i j hij
  rw [ChainComplex.linearYonedaObj_d, ChainComplex.linearYonedaObj_d]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  let e := relativeTensorTransposeAddEquiv H P Q hP hi hB hinc hder hQ γ T X
  change (FX).map ((K).d j i) ≫ e i f = e j ((FT).map ((K).d j i) ≫ f)
  have hc := (relativePairConjugationChainIso H P Q hP hi hB hinc hder hQ γ).hom.comm j i
  change F j ≫ conjugatePairMap γ hB ((K).d j i) = (K).d j i ≫ F i at hc
  have ht := tensorHermitianTranspose_precompose γ hB hP (I i) T X ((K).d j i) f
  calc
    _ = ((FX).map ((K).d j i) ≫ (FX).map (F i)) ≫
        tensorHermitianTranspose γ hB hP (I i) T X f := by
      rw [relativeTensorTransposeAddEquiv_apply, Category.assoc]
    _ = (FX).map ((K).d j i ≫ F i) ≫
        tensorHermitianTranspose γ hB hP (I i) T X f := by rw [Functor.map_comp]
    _ = (FX).map (F j ≫ conjugatePairMap γ hB ((K).d j i)) ≫
        tensorHermitianTranspose γ hB hP (I i) T X f :=
      congrArg (fun a ↦ (FX).map a ≫ tensorHermitianTranspose γ hB hP (I i) T X f) hc.symm
    _ = (FX).map (F j) ≫ ((FX).map (conjugatePairMap γ hB ((K).d j i)) ≫
        tensorHermitianTranspose γ hB hP (I i) T X f) := by
      rw [Functor.map_comp, Category.assoc]
    _ = (FX).map (F j) ≫ tensorHermitianTranspose γ hB hP (I j) T X
        ((FT).map ((K).d j i) ≫ f) := congrArg ((FX).map (F j) ≫ ·) ht.symm
    _ = _ := (relativeTensorTransposeAddEquiv_apply H P Q hP hi hB hinc hder hQ γ T X j _).symm

/-- On standard exterior generators, the relative Hermitian comparison conjugates
the Lie algebra arguments as well as the scalar evaluation. -/
theorem relativeTensorHermitianCochainIso_evaluation (n : ℕ)
    (f : (KT).X n ⟶ DX) (v : Fin n → g) (x : X.V) (t : T.V) :
    let Z := relativeExteriorGKModule H P Q hP hi hB hinc hder n
    restrictedHermitianEvaluation T γ hB hP
      (linearMap ((relativeTensorHermitianCochainIso H P Q hP hi hB hinc hder hQ γ T X).hom.f n f)
        (compactLieInducedGenerator H Z.action
          (exteriorPower.ιMulti ℂ n (fun i ↦ H.toSubmodule.mkQ (v i))) ⊗ₜ[ℂ] x)) t =
      conj (restrictedHermitianEvaluation X γ hB hP
        (linearMap f (compactLieInducedGenerator H Z.action
          (exteriorPower.ιMulti ℂ n (fun i ↦ H.toSubmodule.mkQ (γ.lie (v i)))) ⊗ₜ[ℂ] t)) x) := by
  let Z := relativeExteriorGKModule H P Q hP hi hB hinc hder n
  let w := exteriorPower.ιMulti ℂ n (fun i ↦ H.toSubmodule.mkQ (v i))
  change restrictedHermitianEvaluation T γ hB hP
    (linearMap (relativeTensorTransposeAddEquiv H P Q hP hi hB hinc hder hQ γ T X n f)
      (compactLieInducedGenerator H Z.action w ⊗ₜ[ℂ] x)) t = _
  rw [relativeTensorTransposeAddEquiv_apply, linearMap_comp, LinearMap.comp_apply]
  change restrictedHermitianEvaluation T γ hB hP
    (linearMap (tensorHermitianTranspose γ hB hP (I n) T X f)
      (linearMap (F n) (compactLieInducedGenerator H Z.action w) ⊗ₜ[ℂ] x)) t = _
  let j := compactLieInducedGenerator H Z.action
  let c := relativeExteriorConjugation H P Q γ hinc hQ n
  let evaluate : ConjugateSpace (I n).V → ℂ := fun z ↦
    restrictedHermitianEvaluation T γ hB hP
      (linearMap (tensorHermitianTranspose γ hB hP (I n) T X f) (z ⊗ₜ[ℂ] x)) t
  exact (congrArg evaluate
    (relativeInducedConjugationMap_generator H P Q hP hi hB hinc hder hQ γ n w)).trans
      ((tensorHermitianTranspose_evaluation γ hB hP (I n) T X f (j (c w)) x t).trans
        (congrArg (fun z ↦ conj (restrictedHermitianEvaluation X γ hB hP
          (linearMap f (j z ⊗ₜ[ℂ] t)) x))
          (relativeExteriorConjugation_ιMulti H P Q γ hinc hQ n v)))

end ClassicalFPP.LieCochain
