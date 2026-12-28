import Mathlib.CategoryTheory.CommSq
import ClassicalFPP.CompactFiniteHom
import ClassicalFPP.CompactBernsteinComparison
import ClassicalFPP.BernsteinCompactRelativeHomology
import ClassicalFPP.RelativePairCoefficients
import ClassicalFPP.CompactLeviUntwistedDuality
import ClassicalFPP.CohomologicalBottomLayerMap

noncomputable section

open CategoryTheory WithConv Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.PairHecke ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

/-- Naturality of the comparison obtained from relative homology, inverse
duality, and relative cohomology. The same argument applies in both variables. -/
private theorem compactDualitySquare {𝒟 : Type*} [Category 𝒟]
    {A A' B B' M M' N N' : 𝒟}
    (b : A ≅ M) (b' : A' ≅ M') (m : M ≅ N) (m' : M' ≅ N')
    (c : B ≅ N) (c' : B' ≅ N')
    {u : A ⟶ A'} {v : B ⟶ B'} {p : M ⟶ M'} {q : N ⟶ N'}
    (hb : u ≫ b'.hom = b.hom ≫ p) (hm : m.inv ≫ p = q ≫ m'.inv)
    (hc : v ≫ c'.hom = c.hom ≫ q) :
    u ≫ (b' ≪≫ m' ≪≫ c'.symm).hom = (b ≪≫ m ≪≫ c.symm).hom ≫ v := by
  have sm : CommSq q m.symm.hom m'.symm.hom p := ⟨hm.symm⟩
  have sc : CommSq v c.hom c'.hom q := ⟨hc⟩
  exact ((CommSq.mk hb).vert_comp (sm.vert_inv.vert_comp sc.vert_inv)).w

variable {A₀ B g₀ ι κ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq ι] [DecidableEq κ]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (D : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun j ↦ (S j).toSubmodule))
  (hSfin : ∀ j, FiniteDimensional ℂ (S j).toSubmodule)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
  (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))

local notation "KPair" => P.compactLiePair hC
local notation "MPair" => Q.compactLieAtLeviGroup hC
local notation "H" => Q.compactLeviTangent hC
local notation "HPair" => Q.compactLeviTangentPair hC hB
local notation "r" => Q.compactLiePairRestriction hC
local notation "hK" => P.compactLiePair_preservesBracket hC
local notation "hM" => Q.compactLieAtLeviGroup_preservesBracket hC
local notation "hi" => Q.compactLeviTangentPair_adjoint hC hB
local notation "hinc" => Q.compactLeviTangentPair_inclusion hC hB
local notation "hder" => Q.compactLieAtLeviGroup_adjoint_differential hC
local notation "hH" => Q.compactLeviTangentPair_full hC hB
local notation "l" => CompactHecke.localUnit S hS (Singleton.singleton j₀)
local notation "hl" => CompactHecke.integralAtTrivial_left S hS j₀ hj₀
local notation "h₁" => CompactHecke.integralAtTrivial_one S hS j₀ hj₀
local notation "W" => P.k ⧸ LieSubalgebra.toSubmodule (H)

private abbrev ambientBernstein (n : ℕ) :
    Representations.{u} Q.ambientPair ⥤ Representations.{u} P.pairCoordinates :=
  let _ := PairHecke.enoughProjectives S hS hSfin Q.ambient_preservesBracket
  bernsteinDerived D hD hDfin S hS hSfin Q.compactPairRestriction
    P.preservesBracket Q.ambient_preservesBracket n

local notation "BΓ" => ambientBernstein Q D hD hDfin S hS hSfin
local notation "RΓ" => zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
  Q.restriction.toCoalgHom.toLinearMap
local notation "ResK" => restrictLieFunctor P.k.incl
  (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)
local notation "ResM" => restrictLieFunctor P.k.incl
  (Q.compactLieAtLeviGroup_inclusion hC) (Q.compactLieAtLeviGroup_adjoint hC)

private abbrev compactBernstein (n : ℕ) : Representations.{u} (MPair) ⥤ Representations.{u} (KPair) :=
  let _ := PairHecke.enoughProjectives S hS hSfin hM
  bernsteinDerived D hD hDfin S hS hSfin (r) hK hM n

local notation "BK" => compactBernstein Q D hD hDfin S hS hSfin hC
local notation "RK" => zuckermanDerived hK hM Q.restriction.toCoalgHom.toLinearMap

set_option maxHeartbeats 1000000 in
/-- Relative duality compares the middle-degree compact Bernstein and Zuckerman
multiplicity spaces for every compact Lie coefficient. -/
def bernsteinZuckermanMiddle_compactCoefficientHomIso (T : Representations.{u} (KPair))
    [FiniteDimensional ℂ T.V] (V : Representations.{u} (MPair))
    (ε : Module.Dual ℂ (⋀[ℂ]^(Module.finrank ℂ (W)) (W)) ≃ₗ[ℂ] ℂ) :
    ModuleCat.of ℂ (T ⟶ (BK Q.degree).obj V) ≅
      ModuleCat.of ℂ (T ⟶ (RK Q.degree).obj V) := by
  let _ : EnoughProjectives (Representations.{u} (MPair)) :=
    PairHecke.enoughProjectives S hS hSfin hM
  let _ : EnoughInjectives (Representations.{u} (MPair)) := enoughInjectives hM
  let _ : FiniteDimensional ℂ (restrictCompact (r) T).V :=
    inferInstanceAs (FiniteDimensional ℂ T.V)
  let V' := (tensorRight (finiteDualModule hB (restrictCompact (r) T)) hB).obj V
  let J := ProjectiveResolution.of V
  let I := CategoryTheory.InjectiveResolution.of V
  let hCred : IsLinearlyReductive.{u} (ℂ ⊗[ℝ] A₀) :=
    CompactHecke.isLinearlyReductive_of_coalgebra_decomposition D hD i₀ h₀ hC
  let hBred : IsLinearlyReductive.{u} B :=
    CompactHecke.isLinearlyReductive_of_coalgebra_decomposition S hS j₀ hj₀ hB
  let b := bernsteinCompactHomIsoRelativeHomology D hD hDfin S hS hSfin (r)
    hK hM hC hB T (P.compactLiePair_full hC) i₀ h₀ (H) (HPair)
    hi hinc hder hH (l) hl h₁ V J Q.degree
  let c := LieCochain.zuckermanCompactHomIsoRelativeCohomology (H) (MPair) (HPair)
    hM hi hB hinc hder hH hBred (r) hK (P.compactLiePair_full hC) hCred T V I Q.degree
  let m := Q.compactLeviRelativeHomologyIsoCohomologyUntwisted hC hB S hS j₀ hj₀ V' ε
  exact b ≪≫ m ≪≫ c.symm

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The middle-degree comparison of compact multiplicities commutes with
precomposition by a morphism of finite-dimensional compact modules. -/
theorem bernsteinZuckermanMiddle_compactCoefficientHomIso_precomp
    {T T' : Representations.{u} (KPair)} [FiniteDimensional ℂ T.V] [FiniteDimensional ℂ T'.V]
    (f : T ⟶ T') (V : Representations.{u} (MPair))
    (ε : Module.Dual ℂ (⋀[ℂ]^(Module.finrank ℂ (W)) (W)) ≃ₗ[ℂ] ℂ) :
    ((linearCoyoneda ℂ _).map f.op).app ((BK Q.degree).obj V) ≫
      (Q.bernsteinZuckermanMiddle_compactCoefficientHomIso D hD hDfin S hS hSfin hC hB
        i₀ h₀ j₀ hj₀ T V ε).hom =
    (Q.bernsteinZuckermanMiddle_compactCoefficientHomIso D hD hDfin S hS hSfin hC hB
      i₀ h₀ j₀ hj₀ T' V ε).hom ≫
      ((linearCoyoneda ℂ _).map f.op).app ((RK Q.degree).obj V) := by
  let _ : EnoughProjectives (Representations.{u} (MPair)) :=
    PairHecke.enoughProjectives S hS hSfin hM
  let _ : EnoughInjectives (Representations.{u} (MPair)) := enoughInjectives hM
  let J := ProjectiveResolution.of V
  let I := CategoryTheory.InjectiveResolution.of V
  let hCred := CompactHecke.isLinearlyReductive_of_coalgebra_decomposition D hD i₀ h₀ hC
  let hBred := CompactHecke.isLinearlyReductive_of_coalgebra_decomposition S hS j₀ hj₀ hB
  let F₀ := (linearCoyoneda ℂ _).obj (Opposite.op T)
  let F₁ := (linearCoyoneda ℂ _).obj (Opposite.op T')
  let u : F₁ ⟶ F₀ := (linearCoyoneda ℂ _).map f.op
  let b (U : Representations.{u} (KPair)) [FiniteDimensional ℂ U.V] :=
    bernsteinCompactHomIsoRelativeHomology D hD hDfin S hS hSfin (r)
      hK hM hC hB U (P.compactLiePair_full hC) i₀ h₀ (H) (HPair)
      hi hinc hder hH (l) hl h₁ V J Q.degree
  let c (U : Representations.{u} (KPair)) [FiniteDimensional ℂ U.V] :=
    LieCochain.zuckermanCompactHomIsoRelativeCohomology (H) (MPair) (HPair)
      hM hi hB hinc hder hH hBred (r) hK (P.compactLiePair_full hC) hCred U V I Q.degree
  let m (U : Representations.{u} (KPair)) [FiniteDimensional ℂ U.V] :=
    let _ : FiniteDimensional ℂ (restrictCompact (r) U).V :=
      inferInstanceAs (FiniteDimensional ℂ U.V)
    let V' := (tensorRight (finiteDualModule hB (restrictCompact (r) U)) hB).obj V
    Q.compactLeviRelativeHomologyIsoCohomologyUntwisted hC hB S hS j₀ hj₀ V' ε
  let _ : FiniteDimensional ℂ ((restrictCompactFunctor (r)).obj T).V :=
    inferInstanceAs (FiniteDimensional ℂ T.V)
  let _ : FiniteDimensional ℂ ((restrictCompactFunctor (r)).obj T').V :=
    inferInstanceAs (FiniteDimensional ℂ T'.V)
  let a := tensorRightFactorMap hB V (finiteDualModuleMap hB ((restrictCompactFunctor (r)).map f))
  let p := HomologicalComplex.homologyMap
    (LieCochain.compactPairRelativeCoefficientChainMap (H) (MPair) (HPair) hM hi hB a) Q.degree
  let q := HomologicalComplex.homologyMap
    (LieCochain.relativePairCoefficientCochainMap (H) (MPair) (HPair) hM hi hB hinc hder hH a)
    Q.degree
  have hb : u.app _ ≫ (b T).hom = (b T').hom ≫ p :=
    bernsteinCompactHomIsoRelativeHomology_precomp D hD hDfin S hS hSfin (r)
      hK hM hC hB T (P.compactLiePair_full hC) i₀ h₀ (H) (HPair) hi hinc hder hH
      (l) hl h₁ f V J Q.degree
  have hm' : (m T').inv ≫ p = q ≫ (m T).inv :=
    Q.compactLeviUntwistedDuality_inv_naturality hC hB S hS j₀ hj₀ a ε
  have hc : u.app _ ≫ (c T).hom = (c T').hom ≫ q :=
    LieCochain.zuckermanCompactHomIsoRelativeCohomology_precomp (H) (MPair) (HPair)
      hM hi hB hinc hder hH hBred (r) hK (P.compactLiePair_full hC) hCred T V I f Q.degree
  exact compactDualitySquare (b T') (b T) (m T') (m T) (c T') (c T) hb hm' hc

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The middle-degree compact comparison is natural in the inducing coefficient. -/
theorem bernsteinZuckermanMiddle_compactCoefficientHomIso_naturality
    (T : Representations.{u} (KPair)) [FiniteDimensional ℂ T.V]
    {V V' : Representations.{u} (MPair)} (a : V ⟶ V')
    (ε : Module.Dual ℂ (⋀[ℂ]^(Module.finrank ℂ (W)) (W)) ≃ₗ[ℂ] ℂ) :
    ((linearCoyoneda ℂ _).obj (Opposite.op T)).map ((BK Q.degree).map a) ≫
      (Q.bernsteinZuckermanMiddle_compactCoefficientHomIso D hD hDfin S hS hSfin hC hB
        i₀ h₀ j₀ hj₀ T V' ε).hom =
    (Q.bernsteinZuckermanMiddle_compactCoefficientHomIso D hD hDfin S hS hSfin hC hB
      i₀ h₀ j₀ hj₀ T V ε).hom ≫
      ((linearCoyoneda ℂ _).obj (Opposite.op T)).map ((RK Q.degree).map a) := by
  let _ : EnoughProjectives (Representations.{u} (MPair)) :=
    PairHecke.enoughProjectives S hS hSfin hM
  let _ : EnoughInjectives (Representations.{u} (MPair)) := enoughInjectives hM
  let _ : FiniteDimensional ℂ (restrictCompact (r) T).V :=
    inferInstanceAs (FiniteDimensional ℂ T.V)
  let J := ProjectiveResolution.of V
  let J' := ProjectiveResolution.of V'
  let I := CategoryTheory.InjectiveResolution.of V
  let I' := CategoryTheory.InjectiveResolution.of V'
  let φ : ProjectiveResolution.Hom J J' a :=
    { hom := ProjectiveResolution.lift a J J'
      hom_f_zero_comp_π_f_zero := by
        simpa only [ChainComplex.single₀_map_f_zero] using
          ProjectiveResolution.lift_commutes_zero a J J' }
  let ψ : InjectiveResolution.Hom I I' a :=
    { hom := InjectiveResolution.desc a I' I
      ι_f_zero_comp_hom_f_zero := by
        simpa only [CochainComplex.single₀_map_f_zero] using
          InjectiveResolution.desc_commutes_zero a I' I }
  let hCred := CompactHecke.isLinearlyReductive_of_coalgebra_decomposition D hD i₀ h₀ hC
  let hBred := CompactHecke.isLinearlyReductive_of_coalgebra_decomposition S hS j₀ hj₀ hB
  let b (Y : Representations.{u} (MPair)) (JY : ProjectiveResolution Y) :=
    bernsteinCompactHomIsoRelativeHomology D hD hDfin S hS hSfin (r)
      hK hM hC hB T (P.compactLiePair_full hC) i₀ h₀ (H) (HPair)
      hi hinc hder hH (l) hl h₁ Y JY Q.degree
  let c (Y : Representations.{u} (MPair)) (IY : CategoryTheory.InjectiveResolution Y) :=
    LieCochain.zuckermanCompactHomIsoRelativeCohomology (H) (MPair) (HPair)
      hM hi hB hinc hder hH hBred (r) hK (P.compactLiePair_full hC) hCred T Y IY Q.degree
  let G₀ := tensorRight (finiteDualModule hB (restrictCompact (r) T)) hB
  let LB := bernsteinDerived D hD hDfin S hS hSfin (r) hK hM Q.degree
  let RG := zuckermanDerived hK hM (r).coordinate.toCoalgHom.toLinearMap Q.degree
  let m (Y : Representations.{u} (MPair)) :=
    Q.compactLeviRelativeHomologyIsoCohomologyUntwisted hC hB S hS j₀ hj₀ (G₀.obj Y) ε
  let H_T := (linearCoyoneda ℂ _).obj (Opposite.op T)
  let p := HomologicalComplex.homologyMap
    (LieCochain.compactPairRelativeCoefficientChainMap (H) (MPair) (HPair) hM hi hB (G₀.map a))
    Q.degree
  let q := HomologicalComplex.homologyMap
    (LieCochain.relativePairCoefficientCochainMap (H) (MPair) (HPair) hM hi hB hinc hder hH
      (G₀.map a)) Q.degree
  have hb : H_T.map (LB.map a) ≫ (b V' J').hom = (b V J).hom ≫ p :=
    bernsteinCompactHomIsoRelativeHomology_naturality D hD hDfin S hS hSfin (r)
      hK hM hC hB T (P.compactLiePair_full hC) i₀ h₀ (H) (HPair)
      hi hinc hder hH (l) hl h₁ a J J' φ Q.degree
  have hm' : (m V).inv ≫ p = q ≫ (m V').inv :=
    Q.compactLeviUntwistedDuality_inv_naturality hC hB S hS j₀ hj₀ (G₀.map a) ε
  have hc : H_T.map (RG.map a) ≫ (c V' I').hom = (c V I).hom ≫ q :=
    LieCochain.zuckermanCompactHomIsoRelativeCohomology_naturality (H) (MPair) (HPair)
      hM hi hB hinc hder hH hBred (r) hK (P.compactLiePair_full hC) hCred T V I a I' ψ Q.degree
  exact compactDualitySquare (b V J) (b V' J') (m V) (m V') (c V I) (c V' I') hb hm' hc

local notation "C" => Q.bernsteinZuckermanMiddle_compactCoefficientHomIso D hD hDfin S hS hSfin
  hC hB i₀ h₀ j₀ hj₀

set_option maxHeartbeats 1000000 in
/-- The ambient multiplicity comparison is the compact-coefficient comparison
conjugated by the two isomorphisms for restriction of the Lie algebra. -/
def bernsteinZuckermanMiddle_compactHomIso (T : Representations.{u} (KPair))
    [FiniteDimensional ℂ T.V] (X : Representations.{u} Q.ambientPair)
    (ε : Module.Dual ℂ (⋀[ℂ]^(Module.finrank ℂ (W)) (W)) ≃ₗ[ℂ] ℂ) :
    ModuleCat.of ℂ (T ⟶ (ResK).obj ((BΓ Q.degree).obj X)) ≅
      ModuleCat.of ℂ (T ⟶ (ResK).obj ((RΓ Q.degree).obj X)) := by
  let F := (linearCoyoneda ℂ _).obj (Opposite.op T)
  let b := (Q.bernsteinDerived_compactLieIso D hD hDfin S hS hSfin hC hB (l) hl h₁ Q.degree).app X
  let c := (Q.zuckermanDerived_compactLieIso hC hB Q.degree).app X
  exact F.mapIso b ≪≫ C T ((ResM).obj X) ε ≪≫ F.mapIso c.symm

set_option maxHeartbeats 1950000 in
set_option backward.isDefEq.respectTransparency false in
theorem bernsteinZuckermanMiddle_compactHomIso_precomp
    {T T' : Representations.{u} (KPair)} [FiniteDimensional ℂ T.V] [FiniteDimensional ℂ T'.V]
    (f : T ⟶ T') (X : Representations.{u} Q.ambientPair)
    (ε : Module.Dual ℂ (⋀[ℂ]^(Module.finrank ℂ (W)) (W)) ≃ₗ[ℂ] ℂ) :
    ((linearCoyoneda ℂ _).map f.op).app ((ResK).obj ((BΓ Q.degree).obj X)) ≫
      (Q.bernsteinZuckermanMiddle_compactHomIso D hD hDfin S hS hSfin hC hB
        i₀ h₀ j₀ hj₀ T X ε).hom =
    (Q.bernsteinZuckermanMiddle_compactHomIso D hD hDfin S hS hSfin hC hB
      i₀ h₀ j₀ hj₀ T' X ε).hom ≫
      ((linearCoyoneda ℂ _).map f.op).app ((ResK).obj ((RΓ Q.degree).obj X)) := by
  let V := (ResM).obj X
  let F₀ := (linearCoyoneda ℂ _).obj (Opposite.op T)
  let F₁ := (linearCoyoneda ℂ _).obj (Opposite.op T')
  let u : F₁ ⟶ F₀ := (linearCoyoneda ℂ _).map f.op
  let b := (Q.bernsteinDerived_compactLieIso D hD hDfin S hS hSfin hC hB (l) hl h₁ Q.degree).app X
  let c := (Q.zuckermanDerived_compactLieIso hC hB Q.degree).app X
  have hm := Q.bernsteinZuckermanMiddle_compactCoefficientHomIso_precomp D hD hDfin
    S hS hSfin hC hB i₀ h₀ j₀ hj₀ f V ε
  change u.app _ ≫ (F₀.map b.hom ≫ (C T V ε).hom ≫ F₀.map c.inv) =
    (F₁.map b.hom ≫ (C T' V ε).hom ≫ F₁.map c.inv) ≫ u.app _
  exact ((CommSq.mk (u.naturality b.hom).symm).vert_comp
    ((CommSq.mk hm).vert_comp (CommSq.mk (u.naturality c.inv).symm))).w

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem bernsteinZuckermanMiddle_compactHomIso_naturality
    (T : Representations.{u} (KPair)) [FiniteDimensional ℂ T.V]
    {X X' : Representations.{u} Q.ambientPair} (f : X ⟶ X')
    (ε : Module.Dual ℂ (⋀[ℂ]^(Module.finrank ℂ (W)) (W)) ≃ₗ[ℂ] ℂ) :
    ((linearCoyoneda ℂ _).obj (Opposite.op T)).map ((ResK).map ((BΓ Q.degree).map f)) ≫
      (Q.bernsteinZuckermanMiddle_compactHomIso D hD hDfin S hS hSfin hC hB
        i₀ h₀ j₀ hj₀ T X' ε).hom =
    (Q.bernsteinZuckermanMiddle_compactHomIso D hD hDfin S hS hSfin hC hB
      i₀ h₀ j₀ hj₀ T X ε).hom ≫
      ((linearCoyoneda ℂ _).obj (Opposite.op T)).map ((ResK).map ((RΓ Q.degree).map f)) := by
  let F := (linearCoyoneda ℂ _).obj (Opposite.op T)
  let b := Q.bernsteinDerived_compactLieIso D hD hDfin S hS hSfin hC hB (l) hl h₁ Q.degree
  let c := Q.zuckermanDerived_compactLieIso hC hB Q.degree
  have hm := Q.bernsteinZuckermanMiddle_compactCoefficientHomIso_naturality D hD hDfin
    S hS hSfin hC hB i₀ h₀ j₀ hj₀ T ((ResM).map f) ε
  change F.map ((ResK).map ((BΓ Q.degree).map f)) ≫
      (F.map (b.hom.app X') ≫ (C T ((ResM).obj X') ε).hom ≫ F.map (c.inv.app X')) =
    (F.map (b.hom.app X) ≫ (C T ((ResM).obj X) ε).hom ≫ F.map (c.inv.app X)) ≫
      F.map ((ResK).map ((RΓ Q.degree).map f))
  exact ((F.map_commSq (CommSq.mk (b.hom.naturality f))).vert_comp
    ((CommSq.mk hm).vert_comp (F.map_commSq (CommSq.mk (c.inv.naturality f))))).w

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- In the middle degree the multiplicity-space comparisons are induced by a
single isomorphism after restriction to the compact Lie algebra. -/
theorem exists_bernsteinZuckermanMiddle_compactIso (X : Representations.{u} Q.ambientPair)
    (ε : Module.Dual ℂ (⋀[ℂ]^(Module.finrank ℂ (W)) (W)) ≃ₗ[ℂ] ℂ) :
    ∃ e : (ResK).obj ((BΓ Q.degree).obj X) ≅ (ResK).obj ((RΓ Q.degree).obj X),
      ∀ (T : Representations.{u} (KPair)) [FiniteDimensional ℂ T.V]
        (f : T ⟶ (ResK).obj ((BΓ Q.degree).obj X)),
        f ≫ e.hom = (Q.bernsteinZuckermanMiddle_compactHomIso D hD hDfin S hS hSfin
          hC hB i₀ h₀ j₀ hj₀ T X ε).hom f := by
  let E (T : Representations.{u} (KPair)) [FiniteDimensional ℂ T.V] :=
    (Q.bernsteinZuckermanMiddle_compactHomIso D hD hDfin S hS hSfin hC hB
      i₀ h₀ j₀ hj₀ T X ε).toLinearEquiv
  refine exists_compactIso_of_finiteHomIso (P.compactLiePair_full hC) (fun T _ ↦ E T) ?_
  intro T T' _ _ a f
  have h := Q.bernsteinZuckermanMiddle_compactHomIso_precomp D hD hDfin
    S hS hSfin hC hB i₀ h₀ j₀ hj₀ a X ε
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) f

/-- The compact middle-degree comparison representing the prescribed
isomorphisms on finite-dimensional multiplicity spaces. -/
def bernsteinZuckermanMiddle_compactIso (X : Representations.{u} Q.ambientPair)
    (ε : Module.Dual ℂ (⋀[ℂ]^(Module.finrank ℂ (W)) (W)) ≃ₗ[ℂ] ℂ) :
    (ResK).obj ((BΓ Q.degree).obj X) ≅ (ResK).obj ((RΓ Q.degree).obj X) :=
  (Q.exists_bernsteinZuckermanMiddle_compactIso D hD hDfin S hS hSfin hC hB
    i₀ h₀ j₀ hj₀ X ε).choose

theorem bernsteinZuckermanMiddle_compactIso_hom_comp
    (T : Representations.{u} (KPair)) [FiniteDimensional ℂ T.V]
    (X : Representations.{u} Q.ambientPair) (f : T ⟶ (ResK).obj ((BΓ Q.degree).obj X))
    (ε : Module.Dual ℂ (⋀[ℂ]^(Module.finrank ℂ (W)) (W)) ≃ₗ[ℂ] ℂ) :
    f ≫ (Q.bernsteinZuckermanMiddle_compactIso D hD hDfin S hS hSfin hC hB
      i₀ h₀ j₀ hj₀ X ε).hom =
    (Q.bernsteinZuckermanMiddle_compactHomIso D hD hDfin S hS hSfin hC hB
      i₀ h₀ j₀ hj₀ T X ε).hom f :=
  (Q.exists_bernsteinZuckermanMiddle_compactIso D hD hDfin S hS hSfin hC hB
    i₀ h₀ j₀ hj₀ X ε).choose_spec T f

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The middle-degree Bernstein and Zuckerman modules are naturally
isomorphic after restriction to the compact Lie algebra. -/
def bernsteinZuckermanMiddle_compactNatIso
    (ε : Module.Dual ℂ (⋀[ℂ]^(Module.finrank ℂ (W)) (W)) ≃ₗ[ℂ] ℂ) :
    (BΓ Q.degree) ⋙ (ResK) ≅ (RΓ Q.degree) ⋙ (ResK) := by
  let e (X : Representations.{u} Q.ambientPair) :=
    Q.bernsteinZuckermanMiddle_compactIso D hD hDfin S hS hSfin hC hB
      i₀ h₀ j₀ hj₀ X ε
  refine NatIso.ofComponents e (fun {X X'} f ↦ ?_)
  apply hom_ext_of_finiteCompactTypes (P.compactLiePair_full hC)
  intro T _ a
  let lb := (ResK).map ((BΓ Q.degree).map f)
  let rg := (ResK).map ((RΓ Q.degree).map f)
  have hX := Q.bernsteinZuckermanMiddle_compactIso_hom_comp D hD hDfin S hS hSfin
    hC hB i₀ h₀ j₀ hj₀ T X a ε
  have hY := Q.bernsteinZuckermanMiddle_compactIso_hom_comp D hD hDfin S hS hSfin
    hC hB i₀ h₀ j₀ hj₀ T X' (a ≫ lb) ε
  have hf :
      (Q.bernsteinZuckermanMiddle_compactHomIso D hD hDfin S hS hSfin hC hB
        i₀ h₀ j₀ hj₀ T X' ε).hom (a ≫ lb) =
      (Q.bernsteinZuckermanMiddle_compactHomIso D hD hDfin S hS hSfin hC hB
        i₀ h₀ j₀ hj₀ T X ε).hom a ≫ rg :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (Q.bernsteinZuckermanMiddle_compactHomIso_naturality D hD hDfin S hS hSfin
        hC hB i₀ h₀ j₀ hj₀ T f ε)) a
  exact (Category.assoc a lb (e X').hom).symm.trans
    (hY.trans (hf.trans ((congrArg (fun k ↦ k ≫ rg) hX.symm).trans
      (Category.assoc a (e X).hom rg))))

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Relative duality gives a natural middle-degree comparison on compact Lie
coefficients, including coefficients without an ambient Lie action. -/
theorem exists_bernsteinZuckermanMiddle_compactCoefficientNatIso
    (ε : Module.Dual ℂ (⋀[ℂ]^(Module.finrank ℂ (W)) (W)) ≃ₗ[ℂ] ℂ) :
    ∃ E : (BK Q.degree) ≅ (RK Q.degree),
      ∀ (V : Representations.{u} (MPair)) (T : Representations.{u} (KPair)) [FiniteDimensional ℂ T.V]
        (f : T ⟶ (BK Q.degree).obj V), f ≫ E.hom.app V = (C T V ε).hom f := by
  have hex (V : Representations.{u} (MPair)) :
      ∃ e : (BK Q.degree).obj V ≅ (RK Q.degree).obj V,
        ∀ (T : Representations.{u} (KPair)) [FiniteDimensional ℂ T.V]
          (f : T ⟶ (BK Q.degree).obj V), f ≫ e.hom = (C T V ε).hom f := by
    refine exists_compactIso_of_finiteHomIso (P.compactLiePair_full hC)
      (fun T _ ↦ (C T V ε).toLinearEquiv) ?_
    intro T T' _ _ a f
    have h := Q.bernsteinZuckermanMiddle_compactCoefficientHomIso_precomp D hD hDfin
      S hS hSfin hC hB i₀ h₀ j₀ hj₀ a V ε
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) f
  choose e he using hex
  refine ⟨NatIso.ofComponents e (fun {V V'} a ↦ ?_), he⟩
  apply hom_ext_of_finiteCompactTypes (P.compactLiePair_full hC)
  intro T _ f
  have h := Q.bernsteinZuckermanMiddle_compactCoefficientHomIso_naturality D hD hDfin
    S hS hSfin hC hB i₀ h₀ j₀ hj₀ T a ε
  simp only [← Category.assoc, he]
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) f

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The compact-coefficient comparison uses the same determinant normalization
as the ambient comparison after restricting the Lie algebra. -/
theorem bernsteinZuckermanMiddle_compactCoefficient_restriction
    (ε : Module.Dual ℂ (⋀[ℂ]^(Module.finrank ℂ (W)) (W)) ≃ₗ[ℂ] ℂ)
    (E : (BK Q.degree) ≅ (RK Q.degree))
    (hE : ∀ (V : Representations.{u} (MPair)) (T : Representations.{u} (KPair)) [FiniteDimensional ℂ T.V]
      (f : T ⟶ (BK Q.degree).obj V), f ≫ E.hom.app V = (C T V ε).hom f)
    (X : Representations.{u} Q.ambientPair) :
    ((Q.bernsteinDerived_compactLieIso D hD hDfin S hS hSfin hC hB (l) hl h₁ Q.degree).hom.app X) ≫
        E.hom.app ((ResM).obj X) =
      (Q.bernsteinZuckermanMiddle_compactNatIso D hD hDfin S hS hSfin hC hB
        i₀ h₀ j₀ hj₀ ε).hom.app X ≫ (Q.zuckermanDerived_compactLieIso hC hB Q.degree).hom.app X := by
  let b := (Q.bernsteinDerived_compactLieIso D hD hDfin S hS hSfin hC hB (l) hl h₁ Q.degree).app X
  let c := (Q.zuckermanDerived_compactLieIso hC hB Q.degree).app X
  let d := (Q.bernsteinZuckermanMiddle_compactNatIso D hD hDfin S hS hSfin hC hB
    i₀ h₀ j₀ hj₀ ε).app X
  apply hom_ext_of_finiteCompactTypes (P.compactLiePair_full hC)
  intro T _ f
  have hf := Q.bernsteinZuckermanMiddle_compactIso_hom_comp D hD hDfin S hS hSfin hC hB
    i₀ h₀ j₀ hj₀ T X f ε
  change f ≫ d.hom = (C T ((ResM).obj X) ε).hom (f ≫ b.hom) ≫ c.inv at hf
  change f ≫ (b.hom ≫ E.hom.app ((ResM).obj X)) = f ≫ (d.hom ≫ c.hom)
  rw [← Category.assoc f b.hom, ← Category.assoc f d.hom, hE, hf]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

set_option maxHeartbeats 1700000 in
set_option backward.isDefEq.respectTransparency false in
/-- The compact Bernstein–Zuckerman comparison carries the derived inclusion
of the compactly generated submodule to the right bottom-layer map. -/
theorem bernsteinZuckermanMiddle_compactCoefficient_bottomLayer
    (ε : Module.Dual ℂ (⋀[ℂ]^(Module.finrank ℂ (W)) (W)) ≃ₗ[ℂ] ℂ)
    (E : (BK Q.degree) ≅ (RK Q.degree))
    (hE : ∀ (V : Representations.{u} (MPair)) (T : Representations.{u} (KPair)) [FiniteDimensional ℂ T.V]
      (f : T ⟶ (BK Q.degree).obj V), f ≫ E.hom.app V = (C T V ε).hom f)
    (Z : Representations.{u} Q.leviPair) :
    let I := Q.oppositeInducedPair (Q.normalizedLevi Z)
    let U := Q.oppositeInducedCompactSubmodule hC Z
    let i : U.asGK ⟶ (ResM).obj I := ofMap U.inclusion U.inclusion_intertwines
    E.hom.app U.asGK ≫ Q.rightCohomologicalInductionBottomLayerMap hC Z hB =
      (BK Q.degree).map i ≫
        (Q.bernsteinDerived_compactLieIso D hD hDfin S hS hSfin hC hB (l) hl h₁ Q.degree).inv.app I ≫
        (Q.bernsteinZuckermanMiddle_compactNatIso D hD hDfin S hS hSfin hC hB
          i₀ h₀ j₀ hj₀ ε).hom.app I ≫
        (ResK).map ((RΓ Q.degree).map (Q.normalizedOppositeToCoinduced Z)) := by
  intro I U i
  let f := Q.normalizedOppositeToCoinduced Z
  let J := Q.normalizedCoinduced.{u, u, u} Z
  let b := (Q.bernsteinDerived_compactLieIso D hD hDfin S hS hSfin hC hB (l) hl h₁ Q.degree).app I
  let c := Q.zuckermanDerived_compactLieIso hC hB Q.degree
  let d := (Q.bernsteinZuckermanMiddle_compactNatIso D hD hDfin S hS hSfin hC hB
    i₀ h₀ j₀ hj₀ ε).app I
  have hcomp : b.hom ≫ E.hom.app ((ResM).obj I) = d.hom ≫ (c.app I).hom :=
    Q.bernsteinZuckermanMiddle_compactCoefficient_restriction D hD hDfin S hS hSfin
      hC hB i₀ h₀ j₀ hj₀ ε E hE I
  have hC' : E.hom.app ((ResM).obj I) ≫ (c.app I).inv = b.inv ≫ d.hom := by
    apply (cancel_epi b.hom).mp
    rw [← Category.assoc, hcomp, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Iso.hom_inv_id_assoc]
  have hi' : E.hom.app U.asGK ≫ (RK Q.degree).map i =
      (BK Q.degree).map i ≫ E.hom.app ((ResM).obj I) :=
    (E.hom.naturality i).symm
  have hf : (RK Q.degree).map ((ResM).map f) ≫ (c.app J).inv =
      (c.app I).inv ≫ (ResK).map ((RΓ Q.degree).map f) := c.inv.naturality f
  change E.hom.app U.asGK ≫ ((RK Q.degree).map (i ≫ (ResM).map f) ≫ (c.app J).inv) =
    (BK Q.degree).map i ≫ b.inv ≫ d.hom ≫ (ResK).map ((RΓ Q.degree).map f)
  simp only [Functor.map_comp, Category.assoc]
  rw [(reassoc_of% hi'), hf, (reassoc_of% hC')]

end ClassicalFPP.ProperThetaStableParabolic
