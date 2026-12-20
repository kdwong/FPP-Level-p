import ClassicalFPP.RelativePairCoefficientCochainMap
import ClassicalFPP.CompactZuckermanComputation
import ClassicalFPP.PairTensorCoinvariantAdjunction
import ClassicalFPP.CompactFullProjectivity
import ClassicalFPP.RationalInductionTensorRelation
import ClassicalFPP.PairTensorHomComplex

noncomputable section

open CategoryTheory ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.LieCochain

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

private def trivialTensorIso {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    {P : AlgebraicPair B g} (hB : AlgebraicPointsSeparate B) (T : PairModule.{u} P) :
    (PairModule.tensorRight T hB).obj (relativePairTrivial P) ≅ T := by
  let C := relativePairTrivial P
  let e : (ULift.{u} ℂ ⊗[ℂ] T.V) ≃ₗ[ℂ] T.V :=
    (TensorProduct.congr ULift.moduleEquiv (LinearEquiv.refl ℂ T.V)).trans (TensorProduct.lid ℂ T.V)
  have h (a : ULift.{u} ℂ) (t : T.V) : e (a ⊗ₜ[ℂ] t) = a.down • t := rfl
  refine PairModule.isoOfBijective (PairModule.ofMap e.toLinearMap ⟨?_, ?_⟩) e.bijective
  · intro x v
    have he : e.toLinearMap.comp ((PairModule.tensorProduct C T hB).action x) =
        (T.action x).comp e.toLinearMap := by
      apply TensorProduct.ext'
      intro a t
      simp only [LinearMap.comp_apply]
      change e (0 ⊗ₜ[ℂ] t + a ⊗ₜ[ℂ] T.action x t) = T.action x (e (a ⊗ₜ[ℂ] t))
      rw [TensorProduct.zero_tmul, zero_add, h, h, map_smul]
    exact LinearMap.congr_fun he v
  · symm
    apply colinear_of_algebraicPoints hB
    intro p v
    have he : e.toLinearMap.comp (atPoint p (PairModule.tensorProduct C T hB).coaction) =
        (atPoint p T.coaction).comp e.toLinearMap := by
      apply TensorProduct.ext'
      intro a t
      have ha : atPoint p C.coaction a = a := by
        change LinearMap.tensorComponent p.toLinearMap (a ⊗ₜ[ℂ] (1 : B)) = a
        simp [LinearMap.tensorComponent_tmul]
      change e (atPoint p (PairModule.tensorProduct C T hB).coaction (a ⊗ₜ[ℂ] t)) =
        atPoint p T.coaction (e (a ⊗ₜ[ℂ] t))
      rw [show atPoint p (PairModule.tensorProduct C T hB).coaction (a ⊗ₜ[ℂ] t) =
        atPoint p C.coaction a ⊗ₜ[ℂ] atPoint p T.coaction t from atPoint_tensor p C.coaction T.coaction a t]
      rw [ha, h, h, map_smul]
    exact LinearMap.congr_fun he v

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [FiniteDimensional ℂ g]
  (H : LieSubalgebra ℂ g) (P : AlgebraicPair B g) (Q : AlgebraicPair B H)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact = P.adjoint.coact.comp H.incl.toLinearMap)
  (hB : AlgebraicPointsSeparate B)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      TauCeti.Comodule.coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)
  (hQ : Function.Surjective Q.inclusion) (hred : IsLinearlyReductive.{u} B)
  (T : PairModule.{u} P) [FiniteDimensional ℂ T.V]

local notation "Krel" => relativePairComplex H P Q hP hi hB hinc hder
local notation "F" => PairModule.tensorRight T hB
local notation "G" => PairModule.tensorRight (PairModule.finiteDualModule hB T) hB

omit [FiniteDimensional ℂ T.V] in
private def relativePairTensorResolution
    (hproj : ∀ n, Projective ((F).obj ((Krel).X n))) : ProjectiveResolution T := by
  let J := relativePairProjectiveResolution H P Q hP hi hB hinc hder hQ hred
  let M := (F).mapHomologicalComplex (ComplexShape.down ℕ)
  refine
    { complex := M.obj J.complex
      projective := hproj
      π := (M.map J.π ≫ (HomologicalComplex.singleMapHomologicalComplex _ _ _).hom.app _) ≫
        ((ChainComplex.single₀ (PairModule.{u} P)).mapIso (trivialTensorIso hB T)).hom
      quasiIso := inferInstance }

/-- The standard relative projective resolution of a finite-dimensional pair module. -/
def relativePairProjectiveResolutionTensor : ProjectiveResolution T := by
  letI := PairModule.tensorRight_preservesProjectiveObjects hB T
  let J := relativePairProjectiveResolution H P Q hP hi hB hinc hder hQ hred
  exact relativePairTensorResolution H P Q hP hi hB hinc hder hQ hred T fun n ↦
    Functor.PreservesProjectiveObjects.projective_obj (J.projective n)

omit [FiniteDimensional ℂ T.V] in
/-- The standard relative projective resolution with arbitrary algebraic coefficients. -/
def relativePairProjectiveResolutionArbitrary
    (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1) :
    ProjectiveResolution T := by
  let hredB : IsLinearlyReductive.{u} B := CompactHecke.isLinearlyReductive_of_normalizedIntegral hB l hl h₁
  refine relativePairTensorResolution H P Q hP hi hB hinc hder hQ hredB T ?_
  intro n
  let Z := relativeExteriorPairModule H P Q hP hi hB hinc hder n
  exact Projective.of_iso (RationalInduction.pairInducedTensorIso H P Q hP hi hinc hder hB Z T)
    (RationalInduction.pairInduced_projective_of_integral H P Q hP hi hinc hder hQ hB l hl h₁ _)

set_option maxHeartbeats 540000 in
set_option backward.isDefEq.respectTransparency false in
omit [FiniteDimensional ℂ T.V] in
private def relativePairTensorResolutionHomOfProjective {T' : PairModule.{u} P}
    (a : T ⟶ T')
    (hproj : ∀ n, Projective ((PairModule.tensorRight T hB).obj ((Krel).X n)))
    (hproj' : ∀ n, Projective ((PairModule.tensorRight T' hB).obj ((Krel).X n))) :
    ProjectiveResolution.Hom
      (relativePairTensorResolution H P Q hP hi hB hinc hder hQ hred T hproj)
      (relativePairTensorResolution H P Q hP hi hB hinc hder hQ hred T' hproj') a where
  hom := (NatTrans.mapHomologicalComplex (PairModule.tensorRightFactorNatTrans hB a)
    (ComplexShape.down ℕ)).app (Krel)
  hom_f_zero_comp_π_f_zero := by
    let C := relativePairTrivial P
    let R := relativePairProjectiveResolution H P Q hP hi hB hinc hder hQ hred
    let u := PairModule.tensorRightFactorNatTrans hB a
    let E := relativePairTensorResolution H P Q hP hi hB hinc hder hQ hred T hproj
    let E' := relativePairTensorResolution H P Q hP hi hB hinc hder hQ hred T' hproj'
    have hπ (U : PairModule.{u} P)
        (hU : ∀ n, Projective ((PairModule.tensorRight U hB).obj ((Krel).X n))) :
        (relativePairTensorResolution H P Q hP hi hB hinc hder hQ hred U hU).π.f 0 =
          (PairModule.tensorRight U hB).map (R.π.f 0) ≫ (trivialTensorIso hB U).hom := by
      let F₀ := PairModule.tensorRight U hB
      change (F₀.map (R.π.f 0) ≫
          ((HomologicalComplex.singleMapHomologicalComplex F₀ (ComplexShape.down ℕ) 0).hom.app C).f 0) ≫
          ((ChainComplex.single₀ _).map (trivialTensorIso hB U).hom).f 0 = _
      simp only [HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
        ChainComplex.single₀ObjXSelf, Iso.refl_hom, Iso.refl_inv, ChainComplex.single₀_map_f_zero]
      change (F₀.map (R.π.f 0) ≫ F₀.map (𝟙 C) ≫ 𝟙 (F₀.obj C)) ≫ (trivialTensorIso hB U).hom =
        F₀.map (R.π.f 0) ≫ (trivialTensorIso hB U).hom
      simp only [Category.comp_id]
      have he : F₀.map (R.π.f 0) ≫ F₀.map (𝟙 C) = F₀.map (R.π.f 0) :=
        (F₀.map_comp _ _).symm.trans (congrArg F₀.map (Category.comp_id _))
      exact congrArg (· ≫ (trivialTensorIso hB U).hom) he
    have hu : u.app C ≫ (trivialTensorIso hB T').hom = (trivialTensorIso hB T).hom ≫ a := by
      apply PairModule.hom_ext
      apply TensorProduct.ext'
      intro c t
      change (c : ULift.{u} ℂ).down • PairModule.linearMap a t =
        PairModule.linearMap a ((c : ULift.{u} ℂ).down • t)
      exact (map_smul (PairModule.linearMap a) _ _).symm
    change u.app ((Krel).X 0) ≫ E'.π.f 0 =
      E.π.f 0 ≫ ((ChainComplex.single₀ _).map a).f 0
    have hE : E.π.f 0 = _ := hπ T hproj
    have hE' : E'.π.f 0 = _ := hπ T' hproj'
    rw [hE', hE, ChainComplex.single₀_map_f_zero]
    calc
      _ = (u.app ((Krel).X 0) ≫ (PairModule.tensorRight T' hB).map (R.π.f 0)) ≫
          (trivialTensorIso hB T').hom := (Category.assoc _ _ _).symm
      _ = ((PairModule.tensorRight T hB).map (R.π.f 0) ≫ u.app C) ≫
          (trivialTensorIso hB T').hom :=
        congrArg (· ≫ (trivialTensorIso hB T').hom) (u.naturality (R.π.f 0)).symm
      _ = _ := by rw [Category.assoc, hu, ← Category.assoc]

omit [FiniteDimensional ℂ T.V] in
/-- A morphism of arbitrary algebraic coefficients lifts to the standard relative resolutions. -/
def relativePairArbitraryResolutionHom {T' : PairModule.{u} P} (a : T ⟶ T')
    (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1) :
    ProjectiveResolution.Hom
      (relativePairProjectiveResolutionArbitrary H P Q hP hi hB hinc hder hQ T l hl h₁)
      (relativePairProjectiveResolutionArbitrary H P Q hP hi hB hinc hder hQ T' l hl h₁) a := by
  let red : IsLinearlyReductive.{u} B :=
    CompactHecke.isLinearlyReductive_of_normalizedIntegral hB l hl h₁
  let E := relativePairProjectiveResolutionArbitrary H P Q hP hi hB hinc hder hQ T l hl h₁
  let E' := relativePairProjectiveResolutionArbitrary H P Q hP hi hB hinc hder hQ T' l hl h₁
  exact relativePairTensorResolutionHomOfProjective H P Q hP hi hB hinc hder hQ red T a
    E.projective E'.projective

local notation "J" => relativePairProjectiveResolutionTensor H P Q hP hi hB hinc hder hQ hred T

/-- The equivariant Hom complex of the standard resolution with coefficients is the relative
Chevalley–Eilenberg complex with the corresponding tensor-dual coefficients. -/
def relativePairTensorCochainIso (V : PairModule.{u} P) :
    (J).complex.linearYonedaObj ℂ V ≅
      relativePairCochainComplex H P Q hP hi hB hinc hder ((G).obj V) hQ := by
  exact PairModule.tensorHomCochainIso hB T (Krel) V ≪≫
    relativePairCochainComplexIso H P Q hP hi hB hinc hder ((G).obj V) hQ

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The tensor–Hom identification of relative cochains is natural in the coefficient. -/
theorem relativePairTensorCochainIso_naturality {V V' : PairModule.{u} P} (a : V ⟶ V') :
    linearYonedaObjPostcomp (R := ℂ) (J).complex a ≫
      (relativePairTensorCochainIso H P Q hP hi hB hinc hder hQ hred T V').hom =
    (relativePairTensorCochainIso H P Q hP hi hB hinc hder hQ hred T V).hom ≫
      relativePairCoefficientCochainMap H P Q hP hi hB hinc hder hQ ((G).map a) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  let d := (G).map a
  let e := relativePairCochainEquiv H P Q hP hi hB hinc hder ((G).obj V) hQ n
  let e' := relativePairCochainEquiv H P Q hP hi hB hinc hder ((G).obj V') hQ n
  let t := PairModule.tensorDualHomLinearEquiv hB T ((Krel).X n) V
  let t' := PairModule.tensorDualHomLinearEquiv hB T ((Krel).X n) V'
  change e' (t' (f ≫ a)) = e' (e.symm (e (t f)) ≫ d)
  have ht : t' (f ≫ a) = t f ≫ d := by
    have h := (PairModule.tensorDualAdjunction hB T).homEquiv_naturality_right f a
    rw [PairModule.tensorDualAdjunction, Adjunction.mkOfHomEquiv_homEquiv] at h
    exact h
  exact (congrArg e' ht).trans
    (congrArg (fun u ↦ e' (u ≫ d)) (e.symm_apply_apply (t f))).symm


section Naturality

variable {T' : PairModule.{u} P} [FiniteDimensional ℂ T'.V]

local notation "J'" => relativePairProjectiveResolutionTensor H P Q hP hi hB hinc hder hQ hred T'
local notation "G'" => PairModule.tensorRight (PairModule.finiteDualModule hB T') hB
local notation "Yf" => relativePairCochainEquiv H P Q hP hi hB hinc hder

/-- Tensoring the standard relative resolution with a morphism of finite-dimensional modules. -/
def relativePairTensorResolutionMap (a : T ⟶ T') : (J).complex ⟶ (J').complex :=
  (NatTrans.mapHomologicalComplex (PairModule.tensorRightFactorNatTrans hB a)
    (ComplexShape.down ℕ)).app (Krel)

/-- Precomposition in the tensor factor on the equivariant Hom complex of the relative resolution. -/
def relativePairTensorCochainPrecomp (a : T ⟶ T') (V : PairModule.{u} P) :
    (J').complex.linearYonedaObj ℂ V ⟶ (J).complex.linearYonedaObj ℂ V :=
  linearYonedaObjPrecomp (R := ℂ)
    (relativePairTensorResolutionMap H P Q hP hi hB hinc hder hQ hred T a) V

set_option maxHeartbeats 620000 in
set_option backward.isDefEq.respectTransparency false in
/-- The identification with relative Chevalley–Eilenberg cochains carries precomposition
in the tensor factor to the map of coefficients obtained from its contragredient. -/
theorem relativePairTensorCochainIso_precomp (a : T ⟶ T') (V : PairModule.{u} P) :
    relativePairTensorCochainPrecomp H P Q hP hi hB hinc hder hQ hred T a V ≫
        (relativePairTensorCochainIso H P Q hP hi hB hinc hder hQ hred T V).hom =
      (relativePairTensorCochainIso H P Q hP hi hB hinc hder hQ hred T' V).hom ≫
        relativePairCoefficientCochainMap H P Q hP hi hB hinc hder hQ
          (PairModule.tensorRightFactorMap hB V (PairModule.finiteDualModuleMap hB a)) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  let d := PairModule.tensorRightFactorMap hB V (PairModule.finiteDualModuleMap hB a)
  let e := Yf ((G).obj V) hQ n
  let e' := Yf ((G').obj V) hQ n
  let t := PairModule.tensorDualHomLinearEquiv hB T ((Krel).X n) V
  let t' := PairModule.tensorDualHomLinearEquiv hB T' ((Krel).X n) V
  change e (t (PairModule.tensorRightFactorMap hB ((Krel).X n) a ≫ f)) =
    e ((e').symm (e' (t' f)) ≫ d)
  exact (congrArg e (PairModule.tensorDualHomLinearEquiv_precomp_factor hB a f)).trans
    (congrArg (fun u ↦ e (u ≫ d)) (e'.symm_apply_apply (t' f)).symm)



/-- The tensor-factor map lifts the given morphism to the augmented relative resolutions. -/
def relativePairTensorResolutionHom (a : T ⟶ T') :
    ProjectiveResolution.Hom (J) (J') a :=
  relativePairTensorResolutionHomOfProjective H P Q hP hi hB hinc hder hQ hred T a
    (J).projective (J').projective

end Naturality

section Compact

variable {A : Type u} [CommRing A] [HopfAlgebra ℂ A] {P' : AlgebraicPair A g}
  (hc : AlgebraicPair.CompactRestriction P' P)
  (hP' : EnvelopingCoaction.PreservesBracket P'.adjoint)
  (hfull : Function.Surjective P'.inclusion) (hAred : IsLinearlyReductive.{u} A)
  (W : PairModule.{u} P') [FiniteDimensional ℂ W.V] (V : PairModule.{u} P)
  (I : CategoryTheory.InjectiveResolution V)

private abbrev restrictedCompactType : PairModule.{u} P :=
  (PairModule.restrictCompactFunctor hc).obj W

local notation "Wᵣ" => restrictedCompactType P hc W

/-- The multiplicity of each compact type is computed by relative Chevalley–Eilenberg
cohomology with the tensor-dual coefficient module. -/
def zuckermanCompactHomIsoRelativeCohomology (n : ℕ) :
    letI : FiniteDimensional ℂ (Wᵣ).V := inferInstanceAs (FiniteDimensional ℂ W.V)
    ModuleCat.of ℂ (W ⟶ (PairModule.zuckermanDerived hP' hP hc.coordinate.toCoalgHom.toLinearMap n).obj V) ≅
      (relativePairCochainComplex H P Q hP hi hB hinc hder
        ((PairModule.tensorRight (PairModule.finiteDualModule hB (Wᵣ)) hB).obj V) hQ).homology n := by
  letI : FiniteDimensional ℂ (Wᵣ).V := inferInstanceAs (FiniteDimensional ℂ W.V)
  exact PairModule.zuckermanCompactHomIsoProjective hP' hP hc hfull hAred W V I
      (relativePairProjectiveResolutionTensor H P Q hP hi hB hinc hder hQ hred Wᵣ) n ≪≫
    HomologicalComplex.homologyMapIso (relativePairTensorCochainIso H P Q hP hi hB hinc hder hQ hred Wᵣ V) n


set_option maxHeartbeats 950000 in
set_option backward.isDefEq.respectTransparency false in
/-- The relative-cohomology computation of a compact multiplicity commutes with
precomposition in the compact type. -/
theorem zuckermanCompactHomIsoRelativeCohomology_precomp {W' : PairModule.{u} P'}
    [FiniteDimensional ℂ W'.V] (a : W ⟶ W') (n : ℕ) :
    let _ : FiniteDimensional ℂ (Wᵣ).V := inferInstanceAs (FiniteDimensional ℂ W.V)
    let _ : FiniteDimensional ℂ (restrictedCompactType P hc W').V :=
      inferInstanceAs (FiniteDimensional ℂ W'.V)
    ((linearCoyoneda ℂ _).map a.op).app
        ((PairModule.zuckermanDerived hP' hP hc.coordinate.toCoalgHom.toLinearMap n).obj V) ≫
      (zuckermanCompactHomIsoRelativeCohomology H P Q hP hi hB hinc hder hQ hred
        hc hP' hfull hAred W V I n).hom =
    (zuckermanCompactHomIsoRelativeCohomology H P Q hP hi hB hinc hder hQ hred
        hc hP' hfull hAred W' V I n).hom ≫
      HomologicalComplex.homologyMap
        (relativePairCoefficientCochainMap H P Q hP hi hB hinc hder hQ
          (PairModule.tensorRightFactorMap hB V (PairModule.finiteDualModuleMap hB
            ((PairModule.restrictCompactFunctor hc).map a)))) n := by
  let _ : FiniteDimensional ℂ (Wᵣ).V := inferInstanceAs (FiniteDimensional ℂ W.V)
  let _ : FiniteDimensional ℂ (restrictedCompactType P hc W').V :=
    inferInstanceAs (FiniteDimensional ℂ W'.V)
  let aᵣ := (PairModule.restrictCompactFunctor hc).map a
  let P₀ := relativePairProjectiveResolutionTensor H P Q hP hi hB hinc hder hQ hred (Wᵣ)
  let P₁ := relativePairProjectiveResolutionTensor H P Q hP hi hB hinc hder hQ hred
    (restrictedCompactType P hc W')
  let ψ := relativePairTensorResolutionHom H P Q hP hi hB hinc hder hQ hred (Wᵣ) aᵣ
  let D := relativePairTensorCochainIso H P Q hP hi hB hinc hder hQ hred (Wᵣ) V
  let D' := relativePairTensorCochainIso H P Q hP hi hB hinc hder hQ hred
    (restrictedCompactType P hc W') V
  let γ := relativePairTensorCochainPrecomp H P Q hP hi hB hinc hder hQ hred (Wᵣ) aᵣ V
  let δ := relativePairCoefficientCochainMap H P Q hP hi hB hinc hder hQ
    (PairModule.tensorRightFactorMap hB V (PairModule.finiteDualModuleMap hB aᵣ))
  have hγ : γ ≫ D.hom = D'.hom ≫ δ :=
    relativePairTensorCochainIso_precomp H P Q hP hi hB hinc hder hQ hred (Wᵣ) aᵣ V
  have hD : HomologicalComplex.homologyMap γ n ≫ HomologicalComplex.homologyMap D.hom n =
      HomologicalComplex.homologyMap D'.hom n ≫ HomologicalComplex.homologyMap δ n := by
    exact (HomologicalComplex.homologyMap_comp γ D.hom n).symm.trans
      ((congrArg (fun f ↦ HomologicalComplex.homologyMap f n) hγ).trans
        (HomologicalComplex.homologyMap_comp D'.hom δ n))
  have hA := PairModule.zuckermanCompactHomIsoProjective_precomp hP' hP hc hfull hAred a V I P₀ P₁ ψ n
  let p := ((linearCoyoneda ℂ _).map a.op).app
    ((PairModule.zuckermanDerived hP' hP hc.coordinate.toCoalgHom.toLinearMap n).obj V)
  let A := PairModule.zuckermanCompactHomIsoProjective hP' hP hc hfull hAred W V I P₀ n
  let A' := PairModule.zuckermanCompactHomIsoProjective hP' hP hc hfull hAred W' V I P₁ n
  have hA' : p ≫ A.hom = A'.hom ≫ HomologicalComplex.homologyMap γ n := hA
  change p ≫ A.hom ≫ HomologicalComplex.homologyMap D.hom n =
    (A'.hom ≫ HomologicalComplex.homologyMap D'.hom n) ≫ HomologicalComplex.homologyMap δ n
  simp only [Category.assoc, reassoc_of% hA', hD]

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
/-- The relative-cohomology computation of a Zuckerman multiplicity is natural
in the inducing coefficient. -/
theorem zuckermanCompactHomIsoRelativeCohomology_naturality {V' : PairModule.{u} P}
    (f : V ⟶ V') (I' : CategoryTheory.InjectiveResolution V')
    (ψ : InjectiveResolution.Hom I I' f) (n : ℕ) :
    letI : FiniteDimensional ℂ (Wᵣ).V := inferInstanceAs (FiniteDimensional ℂ W.V)
    ((linearCoyoneda ℂ _).obj (Opposite.op W)).map
        ((PairModule.zuckermanDerived hP' hP hc.coordinate.toCoalgHom.toLinearMap n).map f) ≫
      (zuckermanCompactHomIsoRelativeCohomology H P Q hP hi hB hinc hder hQ hred
        hc hP' hfull hAred W V' I' n).hom =
    (zuckermanCompactHomIsoRelativeCohomology H P Q hP hi hB hinc hder hQ hred
      hc hP' hfull hAred W V I n).hom ≫
      HomologicalComplex.homologyMap
        (relativePairCoefficientCochainMap H P Q hP hi hB hinc hder hQ
          ((PairModule.tensorRight (PairModule.finiteDualModule hB (Wᵣ)) hB).map f)) n := by
  let _ : FiniteDimensional ℂ (Wᵣ).V := inferInstanceAs (FiniteDimensional ℂ W.V)
  let E := relativePairProjectiveResolutionTensor H P Q hP hi hB hinc hder hQ hred (Wᵣ)
  let A₀ := PairModule.zuckermanCompactHomIsoProjective hP' hP hc hfull hAred W V I E n
  let A₁ := PairModule.zuckermanCompactHomIsoProjective hP' hP hc hfull hAred W V' I' E n
  let D₀ := relativePairTensorCochainIso H P Q hP hi hB hinc hder hQ hred (Wᵣ) V
  let D₁ := relativePairTensorCochainIso H P Q hP hi hB hinc hder hQ hred (Wᵣ) V'
  let β := linearYonedaObjPostcomp (R := ℂ) E.complex f
  let δ := relativePairCoefficientCochainMap H P Q hP hi hB hinc hder hQ
    ((PairModule.tensorRight (PairModule.finiteDualModule hB (Wᵣ)) hB).map f)
  let p := ((linearCoyoneda ℂ _).obj (Opposite.op W)).map
    ((PairModule.zuckermanDerived hP' hP hc.coordinate.toCoalgHom.toLinearMap n).map f)
  have hA : p ≫ A₁.hom = A₀.hom ≫ HomologicalComplex.homologyMap β n :=
    PairModule.zuckermanCompactHomIsoProjective_naturality hP' hP hc hfull hAred
      W f I I' ψ E n
  have hD : β ≫ D₁.hom = D₀.hom ≫ δ :=
    relativePairTensorCochainIso_naturality H P Q hP hi hB hinc hder hQ hred (Wᵣ) f
  have hH : HomologicalComplex.homologyMap β n ≫ HomologicalComplex.homologyMap D₁.hom n =
      HomologicalComplex.homologyMap D₀.hom n ≫ HomologicalComplex.homologyMap δ n := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
    exact congrArg (fun a ↦ HomologicalComplex.homologyMap a n) hD
  change p ≫ A₁.hom ≫ HomologicalComplex.homologyMap D₁.hom n =
    (A₀.hom ≫ HomologicalComplex.homologyMap D₀.hom n) ≫ HomologicalComplex.homologyMap δ n
  exact ((CommSq.mk hA).vert_comp (CommSq.mk hH)).w


end Compact

end ClassicalFPP.LieCochain
