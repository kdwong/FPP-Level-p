import ClassicalFPP.HermitianExtTranspose
import ClassicalFPP.HermitianDualComplexNaturality
import Mathlib.CategoryTheory.CommSq

noncomputable section

open CategoryTheory Opposite WithConv ClassicalFPP.RationalComodule ClassicalFPP.CompactHecke

namespace ClassicalFPP.Representations

set_option allowUnsafeReducibility true in
attribute [local irreducible] projectiveHomologyIsoExt injectiveHomologyIsoExt
  hermitianTransposeCochainIso extPostcomposition extPrecomposition

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation] (γ : PairConjugation P) (hB : AlgebraicPointsSeparate B)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : IsLeftIntegral l) (h₁ : l (1 : B) = 1)

local notation "D" => restrictedHermitianDualFunctor γ hB hP
local notation "I" => restrictedHermitianDual_injectiveResolution γ hB hP l hl h₁

set_option backward.isDefEq.respectTransparency false in
/-- A morphism of projective resolutions dualizes to a morphism of the actual injective resolutions. -/
def restrictedHermitianDual_resolutionHom {X Y : Representations.{u} P}
    (R : ProjectiveResolution X) (S : ProjectiveResolution Y) (a : X ⟶ Y)
    (φ : ProjectiveResolution.Hom R S a) :
    CategoryTheory.InjectiveResolution.Hom (I Y S) (I X R) ((D).map a.op) where
  hom := ((D).mapHomologicalComplex (ComplexShape.up ℕ)).map
    ((HomologicalComplex.opFunctor (Representations.{u} P) (ComplexShape.down ℕ)).map φ.hom.op)
  ι_f_zero_comp_hom_f_zero := by
    rw [CochainComplex.single₀_map_f_zero,
      restrictedHermitianDual_injectiveResolution_ι_zero,
      restrictedHermitianDual_injectiveResolution_ι_zero]
    change (D).map (S.π.f 0).op ≫ (D).map (φ.hom.f 0).op =
      (D).map a.op ≫ (D).map (R.π.f 0).op
    have hφ : φ.hom.f 0 ≫ S.π.f 0 = R.π.f 0 ≫ a :=
      φ.hom_f_zero_comp_π_f_zero.trans (by rw [ChainComplex.single₀_map_f_zero])
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, hφ]

set_option allowUnsafeReducibility true in
attribute [local irreducible] restrictedHermitianDual_injectiveResolution

variable [HasExt.{u} (Representations.{u} P)] (X T : Representations.{u} P) (R : ProjectiveResolution X)

set_option backward.isDefEq.respectTransparency false in
/-- The actual Hermitian Ext transpose is natural in the resolved coefficient,
using any augmented lift of the coefficient morphism. -/
theorem hermitianExtTransposeEquiv_naturality_left {Y : Representations.{u} P}
    (S : ProjectiveResolution Y) (a : X ⟶ Y) (φ : ProjectiveResolution.Hom R S a)
    (n : ℕ) (ξ : Abelian.Ext T ((D).obj (op Y)) n) :
    hermitianExtTransposeEquiv γ hB hP l hl h₁ X T R n
        (extPostcomposition (R := ℤ) ((D).map a.op) T n ξ) =
      extPrecomposition (R := ℤ) a ((D).obj (op T)) n
        (hermitianExtTransposeEquiv γ hB hP l hl h₁ Y T S n ξ) := by
  let ψ := restrictedHermitianDual_resolutionHom γ hB hP l hl h₁ R S a φ
  let u := injectiveExtCochainPostcomp (R := ℤ) (I Y S) (I X R) ((D).map a.op) ψ T
  let v := linearYonedaObjPrecomp (R := ℤ) φ.hom ((D).obj (op T))
  let tR : injectiveExtCochains (R := ℤ) (I X R) T ≅
      ChainComplex.linearYonedaObj R.complex ℤ ((D).obj (op T)) := by
    unfold injectiveExtCochains restrictedHermitianDual_injectiveResolution
    exact hermitianTransposeCochainIso γ hB hP R.complex T
  let tS : injectiveExtCochains (R := ℤ) (I Y S) T ≅
      ChainComplex.linearYonedaObj S.complex ℤ ((D).obj (op T)) := by
    unfold injectiveExtCochains restrictedHermitianDual_injectiveResolution
    exact hermitianTransposeCochainIso γ hB hP S.complex T
  let iR := injectiveHomologyIsoExt (R := ℤ) (I X R) T n
  let iS := injectiveHomologyIsoExt (R := ℤ) (I Y S) T n
  let pR := projectiveHomologyIsoExt (R := ℤ) R ((D).obj (op T)) n
  let pS := projectiveHomologyIsoExt (R := ℤ) S ((D).obj (op T)) n
  let eR := iR.symm ≪≫ HomologicalComplex.homologyMapIso tR n ≪≫ pR
  let eS := iS.symm ≪≫ HomologicalComplex.homologyMapIso tS n ≪≫ pS
  have hi := (injectiveHomologyIsoExt_postcomp (R := ℤ)
    (I Y S) (I X R) ((D).map a.op) ψ T n).symm
  have hp := projectiveHomologyIsoExt_precomp (R := ℤ) R S a φ ((D).obj (op T)) n
  have htC : u ≫ tR.hom = tS.hom ≫ v := by
    apply HomologicalComplex.hom_ext
    intro k
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    dsimp only [u, ψ, injectiveExtCochainPostcomp, restrictedHermitianDual_resolutionHom, tR, tS]
    unfold restrictedHermitianDual_injectiveResolution at f ⊢
    unfold hermitianTransposeCochainIso
    change restrictedHermitianTranspose γ hB hP (f ≫ (D).map (φ.hom.f k).op) =
      φ.hom.f k ≫ restrictedHermitianTranspose γ hB hP f
    exact restrictedHermitianTranspose_postcompose γ hB hP f (φ.hom.f k)
  have ht : HomologicalComplex.homologyMap u n ≫ HomologicalComplex.homologyMap tR.hom n =
      HomologicalComplex.homologyMap tS.hom n ≫ HomologicalComplex.homologyMap v n := by
    simpa only [HomologicalComplex.homologyMap_comp] using
      congrArg (fun f ↦ HomologicalComplex.homologyMap f n) htC
  have qi : CommSq (HomologicalComplex.homologyMap u n) iS.hom iR.hom
      (extPostcomposition (R := ℤ) ((D).map a.op) T n) := ⟨hi.symm⟩
  have qt : CommSq (HomologicalComplex.homologyMap u n)
      (HomologicalComplex.homologyMap tS.hom n) (HomologicalComplex.homologyMap tR.hom n)
      (HomologicalComplex.homologyMap v n) := ⟨ht⟩
  have qp : CommSq (HomologicalComplex.homologyMap v n) pS.hom pR.hom
      (extPrecomposition (R := ℤ) a ((D).obj (op T)) n) := ⟨hp⟩
  have he : extPostcomposition (R := ℤ) ((D).map a.op) T n ≫ eR.hom =
      eS.hom ≫ extPrecomposition (R := ℤ) a ((D).obj (op T)) n :=
    ((qi.vert_inv (g := iS) (h := iR)).vert_comp (qt.vert_comp qp)).w
  rw [hermitianExtTransposeEquiv_apply, hermitianExtTransposeEquiv_apply]
  have h := congrArg (fun f ↦ f ξ) he
  dsimp only [eR, eS, iR, iS, pR, pS, tR, tS, HomologicalComplex.homologyMapIso] at h
  unfold restrictedHermitianDual_injectiveResolution at h ⊢
  exact h

end ClassicalFPP.Representations
