import ClassicalFPP.LeftDerivedProjection
import ClassicalFPP.RightDerivedCoherence
import ClassicalFPP.HermitianProjectionComparison

noncomputable section

open CategoryTheory Opposite

namespace ClassicalFPP.HomologyComparison

variable {P Q K M : Type*} [Category* P] [Category* K] [Category* Q] [Category* M]
  [Abelian P] [Abelian K] [Abelian Q] [Abelian M]
  [EnoughProjectives Q] [EnoughProjectives M] [EnoughInjectives Q] [EnoughInjectives M]
  (ResK : P ⥤ K) (ResM : Q ⥤ M) (HP : Pᵒᵖ ⥤ P) (HK : Kᵒᵖ ⥤ K)
  (BP : Q ⥤ P) (BK : M ⥤ K) (ΓP : Q ⥤ P) (ΓK : M ⥤ K)
  [ResK.Additive] [ResM.Additive] [BP.Additive] [BK.Additive] [ΓP.Additive] [ΓK.Additive]
  [ResK.PreservesHomology] [ResM.PreservesHomology]
  [ResM.PreservesProjectiveObjects] [ResM.PreservesInjectiveObjects]

local notation "up" => ComplexShape.up ℕ
local notation "down" => ComplexShape.down ℕ
local notation "ZKc" => Functor.mapHomologicalComplex ΓK (ComplexShape.up ℕ)
local notation "ResKc" => Functor.mapHomologicalComplex ResK (ComplexShape.up ℕ)
local notation "Hmap" => HomologicalComplex.homologyMap

set_option maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Compatibility with restriction can be checked on one projective resolution
and a lift of the change of coefficient on two injective resolutions. -/
theorem derivedSquare_of_resolutions
    (eP : HP ⋙ ResK ≅ ResK.op ⋙ HK)
    (eB : BP ⋙ ResK ≅ ResM ⋙ BK) (eZ : ΓP ⋙ ResK ≅ ResM ⋙ ΓK)
    {X Y : Q} {Y₀ : M} (e : ResM.obj Y ⟶ Y₀) (n : ℕ)
    (J : ProjectiveResolution X) (I : InjectiveResolution Y)
    (I₀ : InjectiveResolution Y₀)
    (q : (ResM.mapHomologicalComplex (up)).obj I.cocomplex ⟶ I₀.cocomplex)
    (hq₀ : (RightDerived.mapInjectiveResolution ResM I).ι.f 0 ≫ q.f 0 = e ≫ I₀.ι.f 0)
    (p : HP.obj (op ((BP.leftDerived n).obj X)) ⟶ (ΓP.rightDerived n).obj Y)
    (s : HK.obj (op ((BK.leftDerived n).obj (ResM.obj X))) ⟶ (ΓK.rightDerived n).obj Y₀)
    (f : HP.obj (op (((BP.mapHomologicalComplex (down)).obj J.complex).homology n)) ⟶
      ((ΓP.mapHomologicalComplex (up)).obj I.cocomplex).homology n)
    (f₀ : HK.obj (op (((BK.mapHomologicalComplex (down)).obj
        (ResM.mapProjectiveResolution J).complex).homology n)) ⟶
      ((ZKc).obj I₀.cocomplex).homology n)
    (hpD : p = HP.map (J.isoLeftDerivedObj BP n).inv.op ≫ f ≫ (I.isoRightDerivedObj ΓP n).inv)
    (hkD : s = HK.map ((ResM.mapProjectiveResolution J).isoLeftDerivedObj BK n).inv.op ≫
      f₀ ≫ (I₀.isoRightDerivedObj ΓK n).inv)
    (h :
      let U := (BP.mapHomologicalComplex (down)).obj J.complex
      let W := (ΓP.mapHomologicalComplex (up)).obj I.cocomplex
      let bC := (Functor.mapHomologicalComplexCompIso eB (down)).app J.complex
      let zC := (Functor.mapHomologicalComplexCompIso eZ (up)).hom.app I.cocomplex
      let b := ((U.sc n).mapHomologyIso ResK).symm ≪≫ HomologicalComplex.homologyMapIso bC n
      ResK.map f ≫ ((W.sc n).mapHomologyIso ResK).inv ≫ Hmap zC n ≫ Hmap ((ZKc).map q) n =
        eP.hom.app (op (U.homology n)) ≫ HK.map b.inv.op ≫ f₀) :
    (ResK.map p ≫ (RightDerived.projectionIso ΓP ResK ResM eZ n).hom.app Y) ≫
      (ΓK.rightDerived n).map e =
    (eP.hom.app (op ((BP.leftDerived n).obj X)) ≫
      HK.map ((LeftDerived.projectionIso BP ResK ResM eB n).inv.app X).op) ≫ s := by
  let J₀ : ProjectiveResolution ((ResM).obj X) := (ResM).mapProjectiveResolution J
  let X₀ := (ResM).obj X
  let I' : CategoryTheory.InjectiveResolution ((ResM).obj Y) :=
    RightDerived.mapInjectiveResolution (ResM) I
  let U : ChainComplex P ℕ :=
    ((BP).mapHomologicalComplex (down)).obj J.complex
  let U₀ : ChainComplex K ℕ :=
    ((BK).mapHomologicalComplex (down)).obj J₀.complex
  let W : CochainComplex P ℕ :=
    ((ΓP).mapHomologicalComplex (up)).obj I.cocomplex
  let W₀ : CochainComplex K ℕ := (ZKc).obj I₀.cocomplex
  let a : (BP.leftDerived n).obj X ≅ U.homology n := J.isoLeftDerivedObj (BP) n
  let a₀ : (BK.leftDerived n).obj X₀ ≅ U₀.homology n := J₀.isoLeftDerivedObj (BK) n
  let c : (ΓP.rightDerived n).obj Y ≅ W.homology n := I.isoRightDerivedObj (ΓP) n
  let c₀ : (ΓK.rightDerived n).obj Y₀ ≅ W₀.homology n := I₀.isoRightDerivedObj (ΓK) n
  let c' : (ΓK.rightDerived n).obj ((ResM).obj Y) ≅
      ((ZKc).obj I'.cocomplex).homology n := I'.isoRightDerivedObj (ΓK) n
  let bC : ((ResK).mapHomologicalComplex (down)).obj U ≅ U₀ :=
    (Functor.mapHomologicalComplexCompIso (eB) (down)).app J.complex
  let zC : (ResKc).obj W ⟶
      (ZKc).obj (((ResM).mapHomologicalComplex (up)).obj I.cocomplex) :=
    (Functor.mapHomologicalComplexCompIso (eZ) (up)).hom.app I.cocomplex
  let b : (ResK).obj (U.homology n) ≅ U₀.homology n :=
    ((U.sc n).mapHomologyIso (ResK)).symm ≪≫ HomologicalComplex.homologyMapIso bC n
  have hb : (LeftDerived.projectionIso (BP) ResK ResM eB n).app X = (ResK).mapIso a ≪≫ b ≪≫ a₀.symm := by
    exact group_middle_projection (ResK.mapIso a) ((U.sc n).mapHomologyIso ResK).symm
      (HomologicalComplex.homologyMapIso bC n) a₀.symm
      (LeftDerived.projectionIso_hom_app_eq (BP) ResK ResM eB n J)
  have hz : (RightDerived.projectionIso (ΓP) ResK ResM eZ n).hom.app Y =
      (ResK).map c.hom ≫ ((W.sc n).mapHomologyIso (ResK)).inv ≫ Hmap zC n ≫ c'.inv := by
    exact RightDerived.projectionIso_hom_app_eq (eZ) I n
  have hz₀ : c'.inv ≫ (ΓK.rightDerived n).map e = Hmap ((ZKc).map q) n ≫ c₀.inv :=
    InjectiveResolution.isoRightDerivedObj_inv_naturality e I' I₀ q hq₀ (ΓK) n
  exact derivedComparison_of_homology (ResK) (HP) (HK) (eP) a a₀ b c c₀ c' f f₀
    ((W.sc n).mapHomologyIso (ResK)).inv (Hmap zC n) (Hmap ((ZKc).map q) n)
    h hb hz hz₀ hpD hkD

end ClassicalFPP.HomologyComparison
