import ClassicalFPP.PairHermitianDualResolution
import ClassicalFPP.PairHermitianFunctorEvaluation
import ClassicalFPP.ResolutionExt

noncomputable section

open CategoryTheory Opposite ClassicalFPP.RationalComodule
open scoped ComplexConjugate

namespace ClassicalFPP.Representations
universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation] (γ : PairConjugation P) (hB : AlgebraicPointsSeparate B)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

local notation "D" => restrictedHermitianDualFunctor γ hB hP
local notation "tr" => restrictedHermitianTranspose γ hB hP
local notation "ev" => fun X ↦ restrictedHermitianEvaluation X γ hB hP

set_option backward.isDefEq.respectTransparency false in
/-- Hermitian transposition is additive on the full equivariant Hom space. -/
theorem restrictedHermitianTranspose_add {X Y : Representations.{u} P}
    (f k : X ⟶ (D).obj (op Y)) : tr (f + k) = tr f + tr k := by
  apply hom_ext
  apply LinearMap.ext
  intro y
  apply restrictedHermitianEvaluation_injective X γ hB hP
  apply LinearMap.ext
  intro x
  simp only [linearMap_add, LinearMap.add_apply, map_add, restrictedHermitianTranspose_evaluation]

set_option backward.isDefEq.respectTransparency false in
/-- The scalar in Hermitian transposition is conjugated. -/
theorem restrictedHermitianTranspose_smul {X Y : Representations.{u} P}
    (a : ℂ) (f : X ⟶ (D).obj (op Y)) : tr (a • f) = conj a • tr f := by
  apply hom_ext
  apply LinearMap.ext
  intro y
  apply restrictedHermitianEvaluation_injective X γ hB hP
  apply LinearMap.ext
  intro x
  simp only [linearMap_smul, LinearMap.smul_apply, map_smul,
    restrictedHermitianTranspose_evaluation, smul_eq_mul, map_mul]

/-- Transposition gives an additive equivalence of the equivariant Hom spaces. -/
def restrictedHermitianTransposeAddEquiv (X Y : Representations.{u} P) :
    (X ⟶ (D).obj (op Y)) ≃+ (Y ⟶ (D).obj (op X)) where
  toEquiv := restrictedHermitianTransposeEquiv γ hB hP
  map_add' := restrictedHermitianTranspose_add γ hB hP

set_option backward.isDefEq.respectTransparency false in
/-- Transposition converts dual postcomposition to precomposition. -/
theorem restrictedHermitianTranspose_postcompose {X Y Y' : Representations.{u} P}
    (f : X ⟶ (D).obj (op Y)) (a : Y' ⟶ Y) :
    tr (f ≫ (D).map a.op) = a ≫ tr f := by
  apply hom_ext
  apply LinearMap.ext
  intro y
  apply restrictedHermitianEvaluation_injective X γ hB hP
  apply LinearMap.ext
  intro x
  change ev X (linearMap (tr (f ≫ (D).map a.op)) y) x =
    ev X (linearMap (tr f) (linearMap a y)) x
  rw [restrictedHermitianTranspose_evaluation, restrictedHermitianTranspose_evaluation]
  exact congrArg conj (restrictedHermitianDualFunctor_evaluation γ hB hP a (linearMap f x) y)

variable (K : ChainComplex (Representations.{u} P) ℕ) (T : Representations.{u} P)

local notation "Kh" => Functor.obj (Functor.mapHomologicalComplex (D) (ComplexShape.up ℕ)) (HomologicalComplex.op K)
local notation "A" => Functor.obj
  (Functor.mapHomologicalComplex (Functor.obj (linearCoyoneda ℤ _) (op T)) (ComplexShape.up ℕ)) (Kh)
local notation "C" => ChainComplex.linearYonedaObj K ℤ (Functor.obj (D) (op T))

set_option backward.isDefEq.respectTransparency false in
/-- Termwise Hermitian transposition identifies the actual two Hom cochain complexes
as complexes of abelian groups, with their original differentials. -/
def hermitianTransposeCochainIso : (A) ≅ (C) := by
  refine HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (restrictedHermitianTransposeAddEquiv γ hB hP T (K.X n)).toIntLinearEquiv.toModuleIso) ?_
  intro i j hij
  rw [ChainComplex.linearYonedaObj_d]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  change K.d j i ≫ tr f = tr (f ≫ (D).map (K.d j i).op)
  exact (restrictedHermitianTranspose_postcompose γ hB hP f (K.d j i)).symm

/-- On arbitrary vectors, the actual cochain comparison is conjugated Hermitian evaluation. -/
theorem hermitianTransposeCochainIso_evaluation (n : ℕ) (f : T ⟶ (D).obj (op (K.X n)))
    (x : (K.X n).V) (t : T.V) :
    ev T (linearMap ((hermitianTransposeCochainIso γ hB hP K T).hom.f n f) x) t =
      conj (ev (K.X n) (linearMap f t) x) :=
  restrictedHermitianTranspose_evaluation γ hB hP f x t

set_option backward.isDefEq.respectTransparency false in
/-- The actual cochain transposition commutes with every chain map in the resolved coefficient. -/
theorem hermitianTransposeCochainIso_naturality
    (L : ChainComplex (Representations.{u} P) ℕ) (f : K ⟶ L) :
    let q := ((D).mapHomologicalComplex (ComplexShape.up ℕ)).map
      ((HomologicalComplex.opFunctor (Representations.{u} P) (ComplexShape.down ℕ)).map f.op)
    ((Functor.obj (linearCoyoneda ℤ _) (op T)).mapHomologicalComplex (ComplexShape.up ℕ)).map q ≫
        (hermitianTransposeCochainIso γ hB hP K T).hom =
      (hermitianTransposeCochainIso γ hB hP L T).hom ≫
        linearYonedaObjPrecomp (R := ℤ) f ((D).obj (op T)) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro α
  change tr (α ≫ (D).map (f.f n).op) = f.f n ≫ tr α
  exact restrictedHermitianTranspose_postcompose γ hB hP α (f.f n)

end ClassicalFPP.Representations
