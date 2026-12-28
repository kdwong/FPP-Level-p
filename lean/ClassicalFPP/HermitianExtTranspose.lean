import ClassicalFPP.HermitianTransposeCochains
import ClassicalFPP.HermitianDualComplexNaturality
import Mathlib.Algebra.Homology.ConcreteCategory

noncomputable section

open CategoryTheory Opposite WithConv ClassicalFPP.RationalComodule ClassicalFPP.CompactHecke
open scoped ComplexConjugate

namespace ClassicalFPP.Representations
universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation] (γ : PairConjugation P) (hB : AlgebraicPointsSeparate B)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : IsLeftIntegral l) (h₁ : l (1 : B) = 1)
  [HasExt.{u} (Representations.{u} P)]
  (X T : Representations.{u} P) (R : ProjectiveResolution X)

local notation "D" => restrictedHermitianDualFunctor γ hB hP
local notation "I" => restrictedHermitianDual_injectiveResolution γ hB hP l hl h₁ X R
local notation "N" => injectiveExtCochains (R := ℤ) (I) T
local notation "M" => ChainComplex.linearYonedaObj R.complex ℤ (Functor.obj (D) (op T))
local notation "t" => hermitianTransposeCochainIso γ hB hP R.complex T
local notation "i" => injectiveHomologyIsoExt (R := ℤ) (I) T
local notation "p" => projectiveHomologyIsoExt (R := ℤ) R (Functor.obj (D) (op T))

/-- Hermitian transposition on ordinary Ext, computed by the actual dual of a projective resolution. -/
def hermitianExtTransposeEquiv (n : ℕ) :
    Abelian.Ext T ((D).obj (op X)) n ≃+ Abelian.Ext X ((D).obj (op T)) n := by
  let e := (i n).symm ≪≫ HomologicalComplex.homologyMapIso (t) n ≪≫ p n
  exact ((forget₂ (ModuleCat ℤ) AddCommGrpCat).mapIso e).addCommGroupIsoToAddEquiv

/-- The additive Ext equivalence has its specified resolution formula on every class. -/
theorem hermitianExtTransposeEquiv_apply (n : ℕ) (ξ : Abelian.Ext T ((D).obj (op X)) n) :
    hermitianExtTransposeEquiv γ hB hP l hl h₁ X T R n ξ =
      (p n).hom (HomologicalComplex.homologyMap (t).hom n ((i n).inv ξ)) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The actual Ext transpose is computed by transposing each prescribed injective cocycle;
its values on all vectors are the conjugates of the original Hermitian evaluations. -/
theorem exists_hermitianExtTranspose_cocycle (n : ℕ) (α : (N).cycles n) :
    ∃ θ : (M).cycles n,
      (hermitianExtTransposeEquiv γ hB hP l hl h₁ X T R n)
        ((i n).hom ((N).homologyπ n α)) = (p n).hom ((M).homologyπ n θ) ∧
      (M).iCycles n θ = restrictedHermitianTranspose γ hB hP ((N).iCycles n α) ∧
      ∀ (x : (R.complex.X n).V) (t₀ : T.V),
        restrictedHermitianEvaluation T γ hB hP (linearMap ((M).iCycles n θ) x) t₀ =
          conj (restrictedHermitianEvaluation (R.complex.X n) γ hB hP
            (linearMap ((N).iCycles n α) t₀) x) := by
  let θ := HomologicalComplex.cyclesMap (t).hom n α
  have ht : (M).iCycles n θ = restrictedHermitianTranspose γ hB hP ((N).iCycles n α) :=
    congrArg (fun F ↦ F α) (HomologicalComplex.cyclesMap_i (t).hom n)
  refine ⟨θ, ?_, ht, ?_⟩
  · change (p n).hom (HomologicalComplex.homologyMap (t).hom n
        ((i n).inv ((i n).hom ((N).homologyπ n α)))) = _
    have hi : (i n).inv ((i n).hom ((N).homologyπ n α)) = (N).homologyπ n α := by
      exact congrArg (fun F ↦ F ((N).homologyπ n α)) (i n).hom_inv_id
    rw [hi]
    exact congrArg (p n).hom
      (congrArg (fun F ↦ F α) (HomologicalComplex.homologyπ_naturality (t).hom n))
  · intro x t₀
    rw [ht]
    exact restrictedHermitianTranspose_evaluation γ hB hP ((N).iCycles n α) x t₀

set_option backward.isDefEq.respectTransparency false in
/-- A closed morphism into the actual dual resolution transposes to a closed projective cocycle. -/
theorem hermitianTranspose_injective_closed (n : ℕ) (f : T ⟶ (I).cocomplex.X (n + 1))
    (hf : f ≫ (I).cocomplex.d (n + 1) (n + 2) = 0) :
    R.complex.d (n + 2) (n + 1) ≫ restrictedHermitianTranspose γ hB hP f = 0 := by
  change f ≫ (D).map (R.complex.d (n + 2) (n + 1)).op = 0 at hf
  calc
    _ = restrictedHermitianTranspose γ hB hP
        (f ≫ (D).map (R.complex.d (n + 2) (n + 1)).op) :=
      (restrictedHermitianTranspose_postcompose γ hB hP f _).symm
    _ = restrictedHermitianTranspose γ hB hP
        (0 : T ⟶ (D).obj (op (R.complex.X (n + 2)))) := congrArg _ hf
    _ = 0 := (restrictedHermitianTransposeAddEquiv γ hB hP T (R.complex.X (n + 2))).map_zero

set_option backward.isDefEq.respectTransparency false in
/-- On native Ext representatives in positive degree, the additive transpose is
the native projective class of the transposed morphism, independently of scalar conventions. -/
theorem hermitianExtTransposeEquiv_extMk_succ (n : ℕ) (f : T ⟶ (I).cocomplex.X (n + 1))
    (hf : f ≫ (I).cocomplex.d (n + 1) (n + 2) = 0) :
    hermitianExtTransposeEquiv γ hB hP l hl h₁ X T R (n + 1)
        ((I).extMk f (n + 2) rfl hf) =
      R.extMk (restrictedHermitianTranspose γ hB hP f) (n + 2) rfl
        (hermitianTranspose_injective_closed γ hB hP l hl h₁ X T R n f hf) := by
  let α := (N).cyclesMk f (n + 2) (CochainComplex.next ℕ (n + 1)) hf
  have hα : (N).iCycles (n + 1) α = f :=
    (N).i_cyclesMk f (n + 2) (CochainComplex.next ℕ (n + 1)) hf
  obtain ⟨θ, hc, ht, _⟩ := exists_hermitianExtTranspose_cocycle γ hB hP l hl h₁ X T R (n + 1) α
  have ht' : (M).iCycles (n + 1) θ = restrictedHermitianTranspose γ hB hP f :=
    ht.trans (congrArg (restrictedHermitianTranspose γ hB hP) hα)
  rw [injectiveHomologyIsoExt_apply_cycle_succ (R := ℤ) (I) T n α f hα hf,
    projectiveHomologyIsoExt_apply_cycle_succ (R := ℤ) R ((D).obj (op T)) n θ
      (restrictedHermitianTranspose γ hB hP f) ht'
      (hermitianTranspose_injective_closed γ hB hP l hl h₁ X T R n f hf)] at hc
  exact hc

set_option backward.isDefEq.respectTransparency false in
/-- In degree zero, the actual Ext transpose is ordinary Hermitian transposition. -/
theorem hermitianExtTransposeEquiv_mk₀ (f : T ⟶ (D).obj (op X)) :
    hermitianExtTransposeEquiv γ hB hP l hl h₁ X T R 0 (Abelian.Ext.mk₀ f) =
      Abelian.Ext.mk₀ (restrictedHermitianTranspose γ hB hP f) := by
  let f₀ := f ≫ (I).ι.f 0
  have hf₀ : f₀ ≫ (I).cocomplex.d 0 1 = 0 := by
    rw [Category.assoc, (I).ι_f_zero_comp_complex_d, CategoryTheory.Limits.comp_zero]
  let α := (N).cyclesMk f₀ 1 (CochainComplex.next ℕ 0) hf₀
  have hα : (N).iCycles 0 α = f ≫ (I).ι.f 0 :=
    (N).i_cyclesMk f₀ 1 (CochainComplex.next ℕ 0) hf₀
  obtain ⟨θ, hc, ht, _⟩ := exists_hermitianExtTranspose_cocycle γ hB hP l hl h₁ X T R 0 α
  have ht' : (M).iCycles 0 θ = R.π.f 0 ≫ restrictedHermitianTranspose γ hB hP f := by
    have he := ht.trans (congrArg (restrictedHermitianTranspose γ hB hP) hα)
    rw [restrictedHermitianDual_injectiveResolution_ι_zero] at he
    exact he.trans (restrictedHermitianTranspose_postcompose γ hB hP f (R.π.f 0))
  rw [injectiveHomologyIsoExt_apply_cycle_zero (R := ℤ) (I) T α f hα,
    projectiveHomologyIsoExt_apply_cycle_zero (R := ℤ) R ((D).obj (op T)) θ
      (restrictedHermitianTranspose γ hB hP f) ht'] at hc
  exact hc

end ClassicalFPP.Representations
