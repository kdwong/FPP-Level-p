import ClassicalFPP.InducedEnvelopingCochainEval
import ClassicalFPP.ResolutionExt
import Mathlib.Algebra.Category.ModuleCat.Algebra

noncomputable section

open CategoryTheory
open scoped ModuleCat

namespace ClassicalFPP.LieCochain

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {g V : Type u} [LieRing g] [LieAlgebra ℂ g]
  (N : LieSubalgebra ℂ g)
  [AddCommGroup V] [Module ℂ V] [Module (UniversalEnvelopingAlgebra ℂ g) V]
  [IsScalarTower ℂ (UniversalEnvelopingAlgebra ℂ g) V]

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "J" => inducedEnvelopingComplex N
local notation "K" => inducedEnvelopingChains N
local notation "boundary" => inducedEnvelopingBoundary N
local notation "E" => inducedEnvelopingCochainEval (V := V) N
local notation "ρ" => inducedEnvelopingCoefficientAction (V := V) N

private abbrev subalgebraBracket : N →ₗ[ℂ] N →ₗ[ℂ] N := (LieAlgebra.ad ℂ N).toLinearMap
local notation "b" => subalgebraBracket N

/-- Evaluation of a morphism out of the induced exterior chains at the
enveloping unit, with the coefficient space's given complex scalar action. -/
def categoricalEnvelopingCochainEval (n : ℕ) :
    ((J).linearYonedaObj ℂ (ModuleCat.of U V)).X n ≃ₗ[ℂ] Cochain N V n :=
  ({ toFun := ModuleCat.Hom.hom
     invFun := ModuleCat.ofHom
     left_inv := fun _ ↦ rfl
     right_inv := fun _ ↦ rfl
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun c F ↦ by
       apply LinearMap.ext
       intro v
       change (algebraMap ℂ U c) • F.hom v = c • F.hom v
       exact IsScalarTower.algebraMap_smul U c (F.hom v) } :
    ((J).linearYonedaObj ℂ (ModuleCat.of U V)).X n ≃ₗ[ℂ] (K n →ₗ[U] V)).trans (E n)

@[simp]
theorem categoricalEnvelopingCochainEval_apply (n : ℕ) (F : ((J).linearYonedaObj ℂ (ModuleCat.of U V)).X n) :
    categoricalEnvelopingCochainEval N n F = E n F.hom := rfl

/-- A realization of the alternating cochains and their differential is
canonically isomorphic to the contravariant Hom complex of the induced
exterior resolution. -/
def inducedEnvelopingCochainComplexIso (C : CochainComplex (ModuleCat.{u} ℂ) ℕ)
    (e : ∀ n, C.X n ≃ₗ[ℂ] Cochain N V n)
    (he : ∀ n (v : C.X n), e (n + 1) (C.d n (n + 1) v) = differential ρ b n (e n v)) :
    (J).linearYonedaObj ℂ (ModuleCat.of U V) ≅ C := by
  let E' (n : ℕ) := (categoricalEnvelopingCochainEval N n).trans (e n).symm
  refine HomologicalComplex.Hom.isoOfComponents (fun n ↦ (E' n).toModuleIso) ?_
  intro i j hij
  obtain rfl : i + 1 = j := hij
  have hd : (J).d (i + 1) i = ModuleCat.ofHom (boundary i) :=
    ChainComplex.of_d (fun n ↦ ModuleCat.of U (K n))
      (fun n ↦ ModuleCat.ofHom (boundary n)) i
  rw [ChainComplex.linearYonedaObj_d, hd]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro F
  change C.d i (i + 1) ((e i).symm (E i F.hom)) =
    (e (i + 1)).symm (E (i + 1) (F.hom.comp (boundary i)))
  apply (e (i + 1)).injective
  rw [he, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  exact (inducedEnvelopingCochainEval_comp_boundary N i F.hom).symm

end ClassicalFPP.LieCochain
