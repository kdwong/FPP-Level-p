import ClassicalFPP.BernsteinZuckermanCompactMultiplicity
import ClassicalFPP.BernsteinCompactTensorAction
import ClassicalFPP.CohomologicalCompactAdjointTransport
import ClassicalFPP.ZuckermanRelativeTensorProjection

noncomputable section

open CategoryTheory WithConv Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.PairHecke ClassicalFPP.RationalComodule
open ClassicalFPP.RationalInduction
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

set_option maxHeartbeats 650000 in
/-- Change both resolutions, then paste the two tensor action squares with
the relative duality square. All maps in the conclusion act on compact
multiplicity spaces. -/
private theorem compact_tensor_square {𝒟 : Type*} [Category 𝒟]
    {A A' B B' P₁ P₂ M M' N N' : 𝒟}
    (b b₀ : A ≅ M) (b' b₀' : A' ≅ M') (m : M ≅ N) (m' : M' ≅ N')
    (c c₀ : B ≅ N) (c' c₀' : B' ≅ N')
    (x : A ⟶ P₁) (y : P₁ ⟶ A') (z : B ⟶ P₂) (w : P₂ ⟶ B')
    (p : M ⟶ M') (q : N ⟶ N')
    (hb : b.hom = b₀.hom) (hb' : b'.hom = b₀'.hom)
    (hc : c.hom = c₀.hom) (hc' : c'.hom = c₀'.hom)
    (h₁ : x ≫ y ≫ b'.hom = b.hom ≫ p)
    (h₂ : m.inv ≫ p = q ≫ m'.inv)
    (h₃ : z ≫ w ≫ c'.hom = c.hom ≫ q) :
    (x ≫ y) ≫ (b₀' ≪≫ m' ≪≫ c₀'.symm).hom =
      (b₀ ≪≫ m ≪≫ c₀.symm).hom ≫ (z ≫ w) := by
  have sb : CommSq (x ≫ y) b.hom b'.hom p := ⟨(Category.assoc _ _ _).trans h₁⟩
  have sm : CommSq q m.symm.hom m'.symm.hom p := ⟨h₂.symm⟩
  have sc : CommSq (z ≫ w) c.hom c'.hom q := ⟨(Category.assoc _ _ _).trans h₃⟩
  rw [← Iso.ext hb, ← Iso.ext hb', ← Iso.ext hc, ← Iso.ext hc']
  exact (sb.vert_comp (sm.vert_inv.vert_comp sc.vert_inv)).w

/-- Restricting an ambient multiplicity comparison gives the value of the
compact comparison on the restricted map. -/
private theorem conjugate_evaluation {𝒜 : Type*} [Category.{u} 𝒜]
    [Preadditive 𝒜] [Linear ℂ 𝒜] {T X Y V W : 𝒜}
    (e : X ≅ V) (d : Y ≅ W) (c : ModuleCat.of ℂ (T ⟶ V) ≅ ModuleCat.of ℂ (T ⟶ W))
    (i : ModuleCat.of ℂ (T ⟶ X) ≅ ModuleCat.of ℂ (T ⟶ Y))
    (hi : i = ((linearCoyoneda ℂ 𝒜).obj (Opposite.op T)).mapIso e ≪≫ c ≪≫
        ((linearCoyoneda ℂ 𝒜).obj (Opposite.op T)).mapIso d.symm)
    (f : T ⟶ X) : i.hom f ≫ d.hom = c.hom (f ≫ e.hom) := by
  rw [hi]
  let v := c.hom (f ≫ e.hom)
  exact (Category.assoc v d.inv d.hom).trans
    ((congrArg (v ≫ ·) d.inv_hom_id).trans (Category.comp_id v))

set_option maxHeartbeats 650000 in
/-- Intertwining on the compact coefficient implies intertwining before
restriction, by cancellation of the target restriction isomorphism. -/
private theorem transport_tensor_square {𝒜 : Type*} [Category.{u} 𝒜]
    [Preadditive 𝒜] [Linear ℂ 𝒜] {T T' X Y V W R S : 𝒜}
    (e : X ≅ V) (d : Y ≅ W)
    (c : ModuleCat.of ℂ (T ⟶ V) ≅ ModuleCat.of ℂ (T ⟶ W))
    (c' : ModuleCat.of ℂ (T' ⟶ V) ≅ ModuleCat.of ℂ (T' ⟶ W))
    (i : ModuleCat.of ℂ (T ⟶ X) ≅ ModuleCat.of ℂ (T ⟶ Y))
    (i' : ModuleCat.of ℂ (T' ⟶ X) ≅ ModuleCat.of ℂ (T' ⟶ Y))
    (hi : i = ((linearCoyoneda ℂ 𝒜).obj (Opposite.op T)).mapIso e ≪≫ c ≪≫
        ((linearCoyoneda ℂ 𝒜).obj (Opposite.op T)).mapIso d.symm)
    (hi' : i' = ((linearCoyoneda ℂ 𝒜).obj (Opposite.op T')).mapIso e ≪≫ c' ≪≫
        ((linearCoyoneda ℂ 𝒜).obj (Opposite.op T')).mapIso d.symm)
    (a : V ⟶ R) (b : W ⟶ S)
    (u : ModuleCat.of ℂ (T ⟶ R) ⟶ ModuleCat.of ℂ (T' ⟶ V))
    (v : ModuleCat.of ℂ (T ⟶ S) ⟶ ModuleCat.of ℂ (T' ⟶ W))
    (h : (((linearCoyoneda ℂ 𝒜).obj (Opposite.op T)).map a ≫ u) ≫ c'.hom =
      c.hom ≫ (((linearCoyoneda ℂ 𝒜).obj (Opposite.op T)).map b ≫ v))
    (f : T ⟶ X) (f' : T' ⟶ X) (g' : T' ⟶ Y)
    (hf : f' ≫ e.hom = u (f ≫ e.hom ≫ a))
    (hg : g' ≫ d.hom = v (i.hom f ≫ d.hom ≫ b)) :
    i'.hom f' = g' := by
  apply (cancel_mono d.hom).mp
  have h₁ := conjugate_evaluation e d c i hi f
  have h₂ := conjugate_evaluation e d c' i' hi' f'
  have h₃ : c'.hom (u ((f ≫ e.hom) ≫ a)) = v (c.hom (f ≫ e.hom) ≫ b) :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) (f ≫ e.hom)
  have hf' : f' ≫ e.hom = u ((f ≫ e.hom) ≫ a) :=
    hf.trans (congrArg u (Category.assoc f e.hom a).symm)
  have hg' : g' ≫ d.hom = v (c.hom (f ≫ e.hom) ≫ b) :=
    hg.trans (congrArg v ((Category.assoc (i.hom f) d.hom b).symm.trans
      (congrArg (· ≫ b) h₁)))
  exact h₂.trans ((congrArg c'.hom hf').trans (h₃.trans hg'.symm))

/-- It suffices to compare the given component on the test object and
on its tensor product with the adjoint representation. -/
private theorem comparison_at_component {𝒜 : Type*} [Category.{u} 𝒜]
    [Preadditive 𝒜] [Linear ℂ 𝒜] {T T' X Y : 𝒜}
    (d : X ⟶ Y) (e : X ≅ Y) (hd : d = e.hom)
    (i : ModuleCat.of ℂ (T ⟶ X) ≅ ModuleCat.of ℂ (T ⟶ Y))
    (i' : ModuleCat.of ℂ (T' ⟶ X) ≅ ModuleCat.of ℂ (T' ⟶ Y))
    (f : T ⟶ X) (g : T' ⟶ X) (v : (T ⟶ Y) → (T' ⟶ Y))
    (hf : f ≫ e.hom = i.hom f) (hg : g ≫ e.hom = i'.hom g)
    (hv : i'.hom g = v (i.hom f)) : g ≫ d = v (f ≫ d) := by
  rw [hd]
  exact hg.trans (hv.trans (congrArg v hf.symm))

variable {A₀ B g₀ ι κ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq ι] [DecidableEq κ]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (D : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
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
local notation "ResK" => restrictLieFunctor P.k.incl
  (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)
local notation "ResM" => restrictLieFunctor P.k.incl
  (Q.compactLieAtLeviGroup_inclusion hC) (Q.compactLieAtLeviGroup_adjoint hC)
local notation "U" => CategoryTheory.Functor.obj (ResK)
  (adjointModule P.pairCoordinates P.preservesBracket P.adjoint_differential)
local notation "act" => compactHom_adjointAction (P.compactLiePair_full hC)
  P.k.incl (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)
  P.preservesBracket P.adjoint_differential hC

local instance middleCompactAdjointFinite : FiniteDimensional ℂ (U).V :=
  inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] g₀))

private abbrev middleAmbientBernstein :
    Representations.{u} Q.ambientPair ⥤ Representations.{u} P.pairCoordinates :=
  let _ := PairHecke.enoughProjectives S hS hSfin Q.ambient_preservesBracket
  bernsteinDerived D hD hDfin S hS hSfin Q.compactPairRestriction
    P.preservesBracket Q.ambient_preservesBracket Q.degree

local notation "BΓ" => middleAmbientBernstein Q D hD hDfin S hS hSfin
local notation "RΓ" => zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
  Q.restriction.toCoalgHom.toLinearMap Q.degree
local notation "MB" => Q.bernsteinZuckermanMiddle_compactHomIso D hD hDfin S hS hSfin
  hC hB i₀ h₀ j₀ hj₀
local notation "RD" => Q.compactLeviRelativeHomologyIsoCohomologyUntwisted hC hB S hS j₀ hj₀
local notation "CH" => LieCochain.relativePairCoefficientCochainFunctor (H) (MPair) (HPair)
  hM hi hB hinc hder hH ⋙ HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) Q.degree
local notation "RH" => LieCochain.compactPairRelativeCoefficientFunctor (H) (MPair) (HPair)
  hM hi hB ⋙ HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.down ℕ) Q.degree

local notation "CCmp" => Q.bernsteinZuckermanMiddle_compactCoefficientHomIso D hD hDfin S hS hSfin
  hC hB i₀ h₀ j₀ hj₀
local notation "CBK" => bernsteinDerived D hD hDfin S hS hSfin (r) hK hM Q.degree
local notation "CRK" => zuckermanDerived hK hM Q.restriction.toCoalgHom.toLinearMap Q.degree
local notation "πB" => bernsteinDerivedContragredientProjectionObj D hD hDfin S hS hSfin
  (r) hK hM i₀ h₀ hC hB
local notation "πR" => zuckermanDerivedTensorDualIsoObj (r) hC hB

set_option maxHeartbeats 2900000 in
set_option maxRecDepth 8500 in
set_option backward.isDefEq.respectTransparency false in
/-- On compact multiplicity spaces the relative comparison commutes with
the operation defined by a map to the tensor product with a contragredient.
The resolutions used for the tensor projections are arbitrary. -/
private theorem compactCoefficient_tensor_square
    (ε : Module.Dual ℂ (⋀[ℂ]^(Module.finrank ℂ (W)) (W)) ≃ₗ[ℂ] ℂ)
    (V : Representations.{u} (MPair))
    (J : ProjectiveResolution V) (I : CategoryTheory.InjectiveResolution V)
    (T L : Representations.{u} (KPair)) [FiniteDimensional ℂ T.V] [FiniteDimensional ℂ L.V] :
    let _ : EnoughProjectives (Representations.{u} (MPair)) := PairHecke.enoughProjectives S hS hSfin hM
    let _ : FiniteDimensional ℂ (restrictCompact (r) L).V := inferInstanceAs (FiniteDimensional ℂ L.V)
    let TL := tensorProduct T L hC
    let _ : FiniteDimensional ℂ TL.V := inferInstanceAs (FiniteDimensional ℂ (T.V ⊗[ℂ] L.V))
    ∀ a : V ⟶ (tensorRight (finiteDualModule hB (restrictCompact (r) L)) hB).obj V,
      let F := (linearCoyoneda ℂ _).obj (Opposite.op T)
      let t := tensorRightHomIso hC T L
      (F.map ((CBK).map a ≫ ((πB) L J Q.degree).inv) ≫ t.inv.app ((CBK).obj V)) ≫
          ((CCmp) TL V ε).hom =
        ((CCmp) T V ε).hom ≫
          (F.map ((CRK).map a ≫ ((πR) L hK hM V I Q.degree).inv) ≫ t.inv.app ((CRK).obj V)) := by
  intro _ _ TL _ a F t
  let _ : EnoughInjectives (Representations.{u} (MPair)) := enoughInjectives hM
  let _ : FiniteDimensional ℂ (restrictCompact (r) T).V := inferInstanceAs (FiniteDimensional ℂ T.V)
  let hCred := CompactHecke.isLinearlyReductive_of_coalgebra_decomposition D hD i₀ h₀ hC
  let hBred := CompactHecke.isLinearlyReductive_of_coalgebra_decomposition S hS j₀ hj₀ hB
  let J₀ := ProjectiveResolution.of V
  let I₀ := CategoryTheory.InjectiveResolution.of V
  let b (W' : Representations.{u} (KPair)) [FiniteDimensional ℂ W'.V] (J' : ProjectiveResolution V) :=
    bernsteinCompactHomIsoRelativeHomology D hD hDfin S hS hSfin (r)
      hK hM hC hB W' (P.compactLiePair_full hC) i₀ h₀ (H) (HPair)
      hi hinc hder hH (l) (hl) (h₁) V J' Q.degree
  let c (W' : Representations.{u} (KPair)) [FiniteDimensional ℂ W'.V] (I' : CategoryTheory.InjectiveResolution V) :=
    LieCochain.zuckermanCompactHomIsoRelativeCohomology (H) (MPair) (HPair)
      hM hi hB hinc hder hH hBred (r) hK (P.compactLiePair_full hC) hCred W' V I' Q.degree
  let d (W' : Representations.{u} (KPair)) [FiniteDimensional ℂ W'.V] :=
    let _ : FiniteDimensional ℂ (restrictCompact (r) W').V := inferInstanceAs (FiniteDimensional ℂ W'.V)
    (RD) ((tensorRight (finiteDualModule hB (restrictCompact (r) W')) hB).obj V) ε
  have hb (W' : Representations.{u} (KPair)) [FiniteDimensional ℂ W'.V] :
      (b W' J).hom = (b W' J₀).hom :=
    bernsteinCompactHomIsoRelativeHomology_resolution D hD hDfin S hS hSfin (r)
      hK hM hC hB (P.compactLiePair_full hC) i₀ h₀ (H) (HPair) hi hinc hder hH
      (l) (hl) (h₁) W' V J J₀ Q.degree
  have hc (W' : Representations.{u} (KPair)) [FiniteDimensional ℂ W'.V] :
      (c W' I).hom = (c W' I₀).hom :=
    LieCochain.zuckermanCompactHomIsoRelativeCohomology_resolution (H) (MPair) (HPair)
      hM hi hB hinc hder hH hBred (r) W' hK (P.compactLiePair_full hC) hCred V I I₀ Q.degree
  let GT := tensorRight (finiteDualModule hB (restrictCompact (r) T)) hB
  let φ := GT.map a ≫ (restrictCompactTensorDualCompIso (r) hC hB T L).hom.app V
  have ht := bernsteinCompactHomIsoRelativeHomology_tensorCoefficient D hD hDfin S hS hSfin (r)
    hK hM hC hB (P.compactLiePair_full hC) i₀ h₀ (H) (HPair) hi hinc hder hH
    (l) (hl) (h₁) T L V a J Q.degree
  have hr := LieCochain.zuckermanCompactHomIsoRelativeCohomology_tensorCoefficient_restricted
    (H) (MPair) (HPair) hM hi hB hinc hder hH hBred (r) hC T L hK
    (P.compactLiePair_full hC) hCred V a I Q.degree
  have hd := Q.compactLeviUntwistedDuality_inv_naturality hC hB S hS j₀ hj₀ φ ε
  exact compact_tensor_square (b T J) (b T J₀) (b TL J) (b TL J₀) (d T) (d TL)
    (c T I) (c T I₀) (c TL I) (c TL I₀)
    (F.map ((CBK).map a ≫ ((πB) L J Q.degree).inv)) (t.inv.app ((CBK).obj V))
    (F.map ((CRK).map a ≫ ((πR) L hK hM V I Q.degree).inv)) (t.inv.app ((CRK).obj V))
    ((RH).map φ) ((CH).map φ) (hb T) (hb TL) (hc T) (hc TL) ht hd hr

set_option maxHeartbeats 3650000 in
set_option maxRecDepth 8500 in
set_option backward.isDefEq.respectTransparency false in
/-- The compact middle-degree comparison preserves ambient Lie evaluation
on every finite-dimensional compact multiplicity space. -/
theorem bernsteinZuckermanMiddle_compactHomIso_adjointAction
    (ε : Module.Dual ℂ (⋀[ℂ]^(Module.finrank ℂ (W)) (W)) ≃ₗ[ℂ] ℂ)
    (X : Representations.{u} Q.ambientPair)
    (T : Representations.{u} (KPair)) [FiniteDimensional ℂ T.V]
    (f : T ⟶ (ResK).obj ((BΓ).obj X)) :
    let _ : FiniteDimensional ℂ (tensorProduct T (U) hC).V :=
      inferInstanceAs (FiniteDimensional ℂ (T.V ⊗[ℂ] (U).V))
    ((MB) (tensorProduct T (U) hC) X ε).hom ((act) f) =
      (act) (((MB) T X ε).hom f) := by
  intro _
  let _ : EnoughProjectives (Representations.{u} Q.ambientPair) :=
    PairHecke.enoughProjectives S hS hSfin Q.ambient_preservesBracket
  let _ : EnoughProjectives (Representations.{u} (MPair)) := PairHecke.enoughProjectives S hS hSfin hM
  let _ := enoughInjectives Q.ambient_preservesBracket
  let eB := (Q.bernsteinDerived_compactLieIso D hD hDfin S hS hSfin hC hB (l) (hl) (h₁) Q.degree).app X
  let eR := (Q.zuckermanDerived_compactLieIso hC hB Q.degree).app X
  let V := (ResM).obj X
  let J := ProjectiveResolution.of X
  let I := CategoryTheory.InjectiveResolution.of X
  let J₀ := Q.cohomologicalCompactProjectiveResolution hC hB (l) (hl) (h₁) X J
  let I₀ := RationalInduction.zuckermanLieRestrictionResolution P.k Q.ambient_preservesBracket
    (Q.compactLieAtLeviGroup_adjoint hC) (Q.compactLieAtLeviGroup_inclusion hC)
    Q.ambient_adjoint_differential X I
  let TU := tensorProduct T (U) hC
  let a := Q.cohomologicalCompactAdjointCoefficient hC hB X
  let t := tensorRightHomIso hC T (U)
  let f' := ((MB) T X ε).hom f
  have h := Q.compactCoefficient_tensor_square D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀
    ε V J₀ I₀ T (U) a
  have hb := Q.bernsteinCompactLie_adjointAction hC hB D hD hDfin S hS hSfin i₀ h₀
    (l) (hl) (h₁) X J Q.degree T f
  have hr := Q.zuckermanCompactLie_adjointAction hC hB X I Q.degree T f'
  exact transport_tensor_square eB eR ((CCmp) T V ε) ((CCmp) TU V ε)
    ((MB) T X ε) ((MB) TU X ε) rfl rfl
    ((CBK).map a ≫ ((πB) (U) J₀ Q.degree).inv)
    ((CRK).map a ≫ ((πR) (U) hK hM V I₀ Q.degree).inv)
    (t.inv.app ((CBK).obj V)) (t.inv.app ((CRK).obj V)) h
    f ((act) f) ((act) f') hb hr

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The middle-degree Bernstein and Zuckerman functors on the same
ambient coefficient are naturally isomorphic as algebraic pair functors. -/
theorem exists_bernsteinZuckermanMiddle_ambientNatIso
    (ε : Module.Dual ℂ (⋀[ℂ]^(Module.finrank ℂ (W)) (W)) ≃ₗ[ℂ] ℂ) :
    ∃ E : (BΓ) ≅ (RΓ), ∀ X, (ResK).map (E.hom.app X) =
      (Q.bernsteinZuckermanMiddle_compactNatIso D hD hDfin S hS hSfin
        hC hB i₀ h₀ j₀ hj₀ ε).hom.app X := by
  let E := Q.bernsteinZuckermanMiddle_compactNatIso D hD hDfin S hS hSfin
    hC hB i₀ h₀ j₀ hj₀ ε
  refine exists_ambientNatIso_of_compactHom_adjointAction
    (P.compactLiePair_full hC) P.k.incl (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)
    P.preservesBracket P.adjoint_differential hC E ?_
  intro X T _ f
  let TU := tensorProduct T (U) hC
  let _ : FiniteDimensional ℂ TU.V := inferInstanceAs (FiniteDimensional ℂ (T.V ⊗[ℂ] (U).V))
  let e := Q.bernsteinZuckermanMiddle_compactIso D hD hDfin S hS hSfin hC hB i₀ h₀ j₀ hj₀ X ε
  have hf := Q.bernsteinZuckermanMiddle_compactIso_hom_comp D hD hDfin S hS hSfin
    hC hB i₀ h₀ j₀ hj₀ T X f ε
  have hg := Q.bernsteinZuckermanMiddle_compactIso_hom_comp D hD hDfin S hS hSfin
    hC hB i₀ h₀ j₀ hj₀ TU X ((act) f) ε
  have hv := Q.bernsteinZuckermanMiddle_compactHomIso_adjointAction D hD hDfin S hS hSfin
    hC hB i₀ h₀ j₀ hj₀ ε X T f
  exact comparison_at_component (E.hom.app X) e rfl ((MB) T X ε) ((MB) TU X ε)
    f ((act) f) (fun w : T ⟶ (ResK).obj ((RΓ).obj X) ↦ (act) w) hf hg hv

end ClassicalFPP.ProperThetaStableParabolic
