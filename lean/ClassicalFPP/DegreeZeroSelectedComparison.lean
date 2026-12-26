import ClassicalFPP.SelectedQuotientRadical
import ClassicalFPP.CoinducedLowestGrading
import ClassicalFPP.OppositeInducedBottomGrading
import ClassicalFPP.PairHermitianFormDescent
import ClassicalFPP.HermitianCompactRestriction
import ClassicalFPP.OppositeComparisonImageIrreducible
import ClassicalFPP.SectionFourPairCoordinateTransport
import ClassicalFPP.RationalConnectedIntertwiners
import ClassicalFPP.RightCohomologicalFunctor
import ClassicalFPP.ExternalBottomLayer
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-! The selected comparison when the compact nilradical has dimension zero. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti.Comodule
open ClassicalFPP.GKModule ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "r" => Q.compactPairRestriction
local notation "Res" => restrictCompactFunctor (r)
local notation "Γ" => zuckermanFunctor (Q := Q.ambientPair) P.preservesBracket
  Q.restriction.toCoalgHom.toLinearMap

/-- In degree zero the full compact tangent algebra lies in the Levi. -/
theorem compactLie_le_levi_of_degree_zero
    (hC : AlgebraicPointsSeparate A) (hdeg : Q.degree = 0) : P.k ≤ Q.l := by
  let T := (Q.compactLeviTangent hC).toSubmodule
  have hd : Module.finrank ℂ (P.k ⧸ T) = 0 := by
    rw [Q.finrank_compactLeviTangentQuotient hC, hdeg, mul_zero]
  have ht : T = ⊤ := Submodule.eq_top_of_finrank_eq (by
    simpa only [hd, zero_add] using T.finrank_quotient_add_finrank)
  intro x hx
  have hm : (⟨x, hx⟩ : P.k) ∈ T := ht.symm ▸ Submodule.mem_top
  dsimp only [T] at hm
  rw [Q.compactLeviTangent_toSubmodule hC] at hm
  exact hm

/-- In degree zero the stabilizer of the grading is the full connected
ambient compact group, as expressed by its coordinate isomorphism. -/
theorem restriction_injective_of_degree_zero
    (hC : AlgebraicPointsSeparate A) (hconn : ∀ e : A, e * e = e → e = 0 ∨ e = 1)
    (hdeg : Q.degree = 0) : Function.Injective Q.restriction := by
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A) :=
    Module.Finite.of_injective P.inclusion.toLinearMap P.injective_inclusion
  letI := P.adjoint
  letI := TauCeti.Comodule.trivial (R := ℂ) (C := A) (M := ℂ)
  let G : 𝔤 := Q.grading
  let f := LinearMap.toSpanSingleton ℂ 𝔤 G
  have hf := colinear_of_lieIntertwining_of_connected hC hconn f (by
    intro D c
    have hD : P.inclusion D ∈ P.k := by
      rw [← show P.inclusion.range = P.k from P.range_eq_fixed]
      exact ⟨D, rfl⟩
    have hbr := Q.mem_levi_iff_grading_lie_eq_zero.mp (Q.compactLie_le_levi_of_degree_zero hC hdeg hD)
    change f (LinearMap.tensorComponent (tangentFunctional A D) (c ⊗ₜ[ℂ] (1 : A))) =
      LinearMap.tensorComponent (tangentFunctional A D) (P.adjoint.coact (c • G))
    have h1 : tangentFunctional A D 1 = 0 := by
      change Coalgebra.counit (R := ℂ) (D.val 1) = (0 : ℂ)
      simp
    rw [LinearMap.tensorComponent_tmul, h1, zero_smul, map_zero]
    change 0 = coactComponent (tangentFunctional A D) (c • (Q.grading : 𝔤))
    rw [P.adjoint_differential]
    have hz : ⁅P.inclusion D, (Q.grading : 𝔤)⁆ = 0 :=
      (lie_skew (P.inclusion D) (Q.grading : 𝔤)).symm.trans
        ((congrArg Neg.neg hbr).trans neg_zero)
    exact ((lie_smul c (P.inclusion D) (Q.grading : 𝔤)).trans
      ((congrArg (fun x : 𝔤 ↦ c • x) hz).trans (smul_zero c))).symm)
  apply Q.restriction_injective_of_grading_fixed
  have h := LinearMap.congr_fun hf (1 : ℂ)
  simpa only [LinearMap.comp_apply, TauCeti.Comodule.trivial_coact_apply, LinearMap.rTensor_tmul,
    f, LinearMap.toSpanSingleton_apply_one] using! h.symm

end ClassicalFPP.ProperThetaStableParabolic

namespace ClassicalFPP.GKModule

universe u

variable {A B g : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : PairCoordinates A g} {Q : PairCoordinates B g}
  (r : PairCoordinates.CompactRestriction P Q)

local notation "Res" => restrictCompactFunctor r
local notation:max "Γ" hP:arg => zuckermanFunctor (Q := Q) hP r.coordinate.toCoalgHom.toLinearMap

private theorem map_action_eq_smul {X Y : GKModule.{u} P} (f : X ⟶ Y)
    (x : g) {s : ℂ} {v : X.V} (h : X.action x v = s • v) :
    Y.action x (linearMap f v) = s • linearMap f v :=
  ((morphism_intertwines f).1 x v).symm.trans
    ((congrArg (linearMap f) h).trans (map_smul (linearMap f) s v))

private theorem postcompose_coaction {X Y : GKModule.{u} P} (f : X ⟶ Y)
    {U : Type u} [AddCommGroup U] [Module ℂ U] (c : TauCeti.Comodule ℂ A U)
    (j : U →ₗ[ℂ] X.V) (hj : j.rTensor A ∘ₗ c.coact = X.coact ∘ₗ j) :
    ((linearMap f).comp j).rTensor A ∘ₗ c.coact = Y.coact ∘ₗ (linearMap f).comp j := by
  let _ := c
  let _ := X.coaction
  let _ := Y.coaction
  let e : Hom ℂ A U X.V := ⟨j, hj⟩
  exact ((toComoduleHom (morphism_intertwines f)).comp e).map_coact

private theorem corestrictedImageIso {X Y : GKModule.{u} P} {X' Y' : GKModule.{u} Q}
    (b : X ⟶ Y) (a : X' ⟶ Y') (p : (Res).obj X ⟶ X') (i : (Res).obj Y ⟶ Y')
    [IsIso p] [IsIso i] (h : (Res).map b ≫ i = p ≫ a) :
    ∃ e : (Res).obj (intertwinerImage b) ≅ intertwinerImage a,
      (Res).map (intertwinerToImage b) ≫ e.hom = p ≫ intertwinerToImage a := by
  refine exists_quotientIso_of_ker_eq _ _ (intertwinerToImage_surjective b)
    ((intertwinerToImage_surjective a).comp (surjective_of_epi p)) ?_
  ext v
  have hv : linearMap i (linearMap b v) = linearMap a (linearMap p v) :=
    LinearMap.congr_fun (congrArg linearMap h) v
  have hb : linearMap (intertwinerToImage b) v = 0 ↔ linearMap b v = 0 :=
    SetLike.ext_iff.mp (ker_intertwinerToImage b) v
  have ha : linearMap (intertwinerToImage a) (linearMap p v) = 0 ↔
      linearMap a (linearMap p v) = 0 := SetLike.ext_iff.mp (ker_intertwinerToImage a) _
  have hz : linearMap b v = 0 ↔ linearMap i (linearMap b v) = 0 :=
    ⟨fun e ↦ (congrArg (linearMap i) e).trans (map_zero (linearMap i)),
      fun e ↦ injective_of_mono i (e.trans (map_zero (linearMap i)).symm)⟩
  exact hb.trans (hz.trans ((congrArg (fun w ↦ w = 0) hv).to_iff.trans ha.symm))

private abbrev restrictionEquiv (h : Function.Bijective r.coordinate) : A ≃ₐc[ℂ] B :=
  BialgEquiv.ofBijective r.coordinate h

private def inverseCompactRestriction (h : Function.Bijective r.coordinate) :
    PairCoordinates.CompactRestriction Q P := by
  let e := restrictionEquiv r h
  let q := coordinateTangentMap e.symm.toBialgHom
  have hrt : (r).tangent = coordinateTangentMap e.toBialgHom := by
    apply LieHom.ext
    intro D
    apply tangentFunctional_injective
    exact ((r).tangent_eq D).symm.trans (coordinateTangentMap_functional e.toBialgHom D).symm
  have hinv : (r).tangent.comp q = LieHom.id := by
    dsimp only [q]
    rw [hrt, ← coordinateTangentMap_comp]
    have h : e.symm.toBialgHom.comp e.toBialgHom = BialgHom.id ℂ A :=
      BialgHom.ext (fun x ↦ e.symm_apply_apply x)
    rw [h, coordinateTangentMap_id]
  refine ⟨e.symm.toBialgHom, q, ?_, fun D ↦ (coordinateTangentMap_functional _ D).symm, ?_⟩
  · rw [(r).inclusion_eq]
    change P.inclusion = P.inclusion.comp ((r).tangent.comp q)
    rw [hinv, LieHom.comp_id]
  · rw [(r).adjoint_eq, ← LinearMap.comp_assoc]
    have hc : e.symm.toBialgHom.toCoalgHom.toLinearMap.comp
        (r).coordinate.toCoalgHom.toLinearMap = LinearMap.id :=
      LinearMap.ext fun x ↦ e.symm_apply_apply x
    rw [← LinearMap.lTensor_comp, hc, LinearMap.lTensor_id, LinearMap.id_comp]

private def compactRestriction_fullyFaithful (hi : Function.Injective r.coordinate) :
    (Res).FullyFaithful := by
  refine ⟨fun {X Y} f ↦ ?_, ?_, ?_⟩
  · let F := linearMap f
    refine ofMap (X := X) (Y := Y) F ⟨(morphism_intertwines f).1, ?_⟩
    exact ((corestrict_colinear_iff r.coordinate.toCoalgHom hi X.coaction Y.coaction F).mp
      (morphism_intertwines f).2.symm).symm
  · exact fun _ ↦ hom_ext rfl
  · exact fun _ ↦ hom_ext rfl

/-- In degree zero, restricting the ordinary Zuckerman counit gives a
natural isomorphism with the original coefficient when the compact
coordinate restriction is bijective. -/
def zuckermanCounitIso_of_coordinate_bijective
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (h : Function.Bijective r.coordinate) : (Γ hP) ⋙ (Res) ≅ 𝟭 (GKModule.{u} Q) := by
  let s := inverseCompactRestriction r h
  let e := restrictionEquiv r h
  let adj := restrictCompactZuckermanAdjunction r hP
  let ff := compactRestriction_fullyFaithful r h.1
  letI : (Res).Full := ff.full
  letI : (Res).Faithful := ff.faithful
  have hmodel (X : GKModule.{u} Q) :
      X ≅ (Res).obj (restrictCompact s X) := by
    refine isoOfLinearEquiv (LinearEquiv.refl ℂ X.V) ⟨fun _ _ ↦ rfl, ?_⟩
    ext v
    change TensorProduct.map LinearMap.id (r).coordinate.toCoalgHom.toLinearMap
      (TensorProduct.map LinearMap.id s.coordinate.toCoalgHom.toLinearMap (X.coact v)) =
        TensorProduct.map LinearMap.id LinearMap.id (X.coact v)
    rw [TensorProduct.map_map, LinearMap.id_comp]
    have hc : (r).coordinate.toCoalgHom.toLinearMap.comp s.coordinate.toCoalgHom.toLinearMap =
        LinearMap.id := LinearMap.ext fun x ↦ e.apply_symm_apply x
    rw [hc]
  letI (X : GKModule.{u} Q) : IsIso (adj.counit.app X) :=
    adj.isIso_counit_app_of_iso (hmodel X)
  letI : IsIso adj.counit := NatIso.isIso_of_isIso_app _
  exact asIso adj.counit

/-- The degree-zero derived functor respects the same counit isomorphism. -/
def derivedZuckermanZeroRestrictionIso_of_coordinate_bijective
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
    (h : Function.Bijective r.coordinate) :
    zuckermanDerived hP hQ r.coordinate.toCoalgHom.toLinearMap 0 ⋙ (Res) ≅
      𝟭 (GKModule.{u} Q) := by
  letI := enoughInjectives hQ
  let adj := restrictCompactZuckermanAdjunction r hP
  letI : (Γ hP).IsRightAdjoint := adj.isRightAdjoint
  exact Functor.isoWhiskerRight (Γ hP).rightDerivedZeroIsoSelf (Res) ≪≫
    zuckermanCounitIso_of_coordinate_bijective r hP h

end ClassicalFPP.GKModule

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "r" => Q.compactPairRestriction
local notation "Res" => restrictCompactFunctor (r)
local notation "Γ" => zuckermanFunctor (Q := Q.ambientPair) P.preservesBracket
  Q.restriction.toCoalgHom.toLinearMap

def degreeZeroZuckermanCounitIso
    (hC : AlgebraicPointsSeparate A) (hconn : ∀ e : A, e * e = e → e = 0 ∨ e = 1)
    (hdeg : Q.degree = 0) : (Γ) ⋙ (Res) ≅ 𝟭 (GKModule.{u} Q.ambientPair) :=
  zuckermanCounitIso_of_coordinate_bijective (r) P.preservesBracket
    ⟨Q.restriction_injective_of_degree_zero hC hconn hdeg, Q.restriction_surjective⟩

/-- Restriction of degree-zero derived Zuckerman gives the original
coefficient when the compact nilradical has dimension zero. -/
def degreeZeroDerivedZuckermanRestrictionIso
    (hC : AlgebraicPointsSeparate A) (hconn : ∀ e : A, e * e = e → e = 0 ∨ e = 1)
    (hdeg : Q.degree = 0) :
    zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
      Q.restriction.toCoalgHom.toLinearMap 0 ⋙ (Res) ≅ 𝟭 (GKModule.{u} Q.ambientPair) :=
  derivedZuckermanZeroRestrictionIso_of_coordinate_bijective (r) P.preservesBracket
    Q.ambient_preservesBracket
    ⟨Q.restriction_injective_of_degree_zero hC hconn hdeg, Q.restriction_surjective⟩

private theorem irred_of_bijective_corestriction
    (hi : Function.Injective Q.restriction)
    {X : GKModule.{u} P.pairCoordinates} {Y : GKModule.{u} Q.ambientPair}
    (f : (Res).obj X ⟶ Y) (hf : Function.Bijective (linearMap f)) (hY : Y.IsIrreducible) :
    X.IsIrreducible := by
  letI := X.coaction
  let _ := corestrictRationalComodule (r).coordinate.toCoalgHom X.coaction
  letI := Y.coaction
  let E := corestrictSubcomoduleOrderIso (r).coordinate.toCoalgHom hi X.coaction
  let F := toComoduleHom (morphism_intertwines f)
  letI : Nontrivial Y.V := hY.1
  obtain ⟨u, v, huv⟩ := exists_pair_ne Y.V
  obtain ⟨u', rfl⟩ := hf.2 u
  obtain ⟨v', rfl⟩ := hf.2 v
  refine ⟨nontrivial_of_ne u' v' (fun h ↦ huv (congrArg (linearMap f) h)), ?_⟩
  intro S hS
  let T := (E S).map F
  have hT (x : 𝔤) (v : Y.V) (hv : v ∈ T) : Y.action x v ∈ T := by
    obtain ⟨w, hw, rfl⟩ := TauCeti.Subcomodule.mem_map.mp hv
    exact TauCeti.Subcomodule.mem_map.mpr ⟨X.action x w, hS x w hw, (morphism_intertwines f).1 x w⟩
  rcases hY.2 T hT with hbot | htop
  · left
    apply bot_unique
    intro w hw
    have hz : F w ∈ T := TauCeti.Subcomodule.mem_map.mpr ⟨w, hw, rfl⟩
    exact TauCeti.Subcomodule.mem_bot.mpr
      (hf.1 ((TauCeti.Subcomodule.mem_bot.mp (hbot ▸ hz)).trans (map_zero (linearMap f)).symm))
  · right
    apply top_unique
    intro w _
    have hw : F w ∈ T := htop.symm ▸ TauCeti.Subcomodule.mem_top (F w)
    obtain ⟨v, hv, he⟩ := TauCeti.Subcomodule.mem_map.mp hw
    exact (show v = w from hf.1 he) ▸ (show v ∈ S from hv)

local notation "R₀" => zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
  Q.restriction.toCoalgHom.toLinearMap 0

/-- The image of the derived parabolic comparison in degree zero is
identified with the ordinary comparison image by the evaluation isomorphism. -/
theorem exists_degreeZeroComparisonImageIso
    (hC : AlgebraicPointsSeparate A) (hconn : ∀ e : A, e * e = e → e = 0 ∨ e = 1)
    (hdeg : Q.degree = 0) (Z : GKModule.{u} Q.leviPair) :
    let a := Q.normalizedOppositeToCoinduced Z
    let b := (R₀).map a
    let η := Q.degreeZeroDerivedZuckermanRestrictionIso hC hconn hdeg
    ∃ e : (Res).obj (intertwinerImage b) ≅ intertwinerImage a,
      (Res).map (intertwinerToImage b) ≫ e.hom = η.hom.app _ ≫ intertwinerToImage a := by
  let a := Q.normalizedOppositeToCoinduced Z
  let b := (R₀).map a
  let η := Q.degreeZeroDerivedZuckermanRestrictionIso hC hconn hdeg
  exact corestrictedImageIso (r) b a
    (η.hom.app _) (η.hom.app _) (η.hom.naturality a)

/-- The image of the actual derived parabolic comparison in degree zero
is the irreducible ordinary comparison image with its ambient compact action. -/
theorem degreeZeroComparisonImage_isIrreducible
    (hC : AlgebraicPointsSeparate A) (hconn : ∀ e : A, e * e = e → e = 0 ∨ e = 1)
    (hdeg : Q.degree = 0) (Z : GKModule.{u} Q.leviPair) (hZ : Z.IsIrreducible)
    (s : ℂ) (hs : ∀ v, (Q.normalizedLevi Z).action Q.gradingInLevi v = s • v) :
    (intertwinerImage ((R₀).map (Q.normalizedOppositeToCoinduced Z))).IsIrreducible := by
  obtain ⟨e, _⟩ := Q.exists_degreeZeroComparisonImageIso hC hconn hdeg Z
  exact Q.irred_of_bijective_corestriction (Q.restriction_injective_of_degree_zero hC hconn hdeg)
    e.hom ⟨injective_of_mono e.hom, surjective_of_epi e.hom⟩
    (Q.normalizedOppositeComparisonImage_isIrreducible_of_scalar Z hC s hs hZ)

local notation "Rmid" => zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
  Q.restriction.toCoalgHom.toLinearMap Q.degree

/-- In compact degree zero, when the prescribed type occurs in the
canonical comparison image, the selected realization can use the whole
comparison image. Every bottom-layer vector in the comparison image
then passes through the same inclusion and the same selected quotient. -/
theorem exists_degreeZeroSelectedComparisonImage
    (hC : AlgebraicPointsSeparate A) (hconn : ∀ e : A, e * e = e → e = 0 ∨ e = 1)
    (hdeg : Q.degree = 0) (Z : GKModule.{u} Q.leviPair) (hZ : Z.IsIrreducible)
    (s : ℂ) (hs : ∀ v, (Q.normalizedLevi Z).action Q.gradingInLevi v = s • v)
    {V : Type u} [AddCommGroup V] [Module ℂ V] (X : HarishChandraAction P V)
    (δ : CompactType A₀)
    (hocc : δ.Occurs (intertwinerImage ((Rmid).map (Q.normalizedOppositeToCoinduced Z))).coaction)
    (hselect : ∀ Y : GKModule.{u} P.pairCoordinates, Y.IsIrreducible →
      GKModule.IsSubquotient Y (Q.rightCohomologicalInduction Q.degree Z) →
      δ.Occurs Y.coaction → Nonempty (X.toGKModule ≅ Y)) :
    ∃ S : BottomLayerSubquotient Q Z X,
      LinearMap.range (linearMap S.inclusion) =
        LinearMap.range (linearMap ((Rmid).map (Q.normalizedOppositeToCoinduced Z))) ∧
      Function.Injective (linearMap S.quotient) := by
  let a := (Rmid).map (Q.normalizedOppositeToCoinduced Z)
  let H := intertwinerImage a
  have hH : H.IsIrreducible := by
    change (intertwinerImage ((Rmid).map (Q.normalizedOppositeToCoinduced Z))).IsIrreducible
    exact (congrArg (fun n ↦ (intertwinerImage
      ((zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
        Q.restriction.toCoalgHom.toLinearMap n).map
          (Q.normalizedOppositeToCoinduced Z))).IsIrreducible) hdeg).mpr
      (Q.degreeZeroComparisonImage_isIrreducible hC hconn hdeg Z hZ s hs)
  let m : H ⟶ Q.rightCohomologicalInduction Q.degree Z :=
    ofMap (linearImage a).inclusion (linearImage a).inclusion_intertwines
  have hm : Function.Injective (linearMap m) := Subtype.val_injective
  obtain ⟨e⟩ := hselect H hH ⟨H, m, 𝟙 H, hm, fun _ ↦ ⟨_, rfl⟩⟩ hocc
  let S : BottomLayerSubquotient Q Z X := ⟨H, m, e.inv, hm, surjective_of_epi e.inv⟩
  refine ⟨S, ?_, injective_of_mono e.inv⟩
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨z, rfl⟩ := intertwinerToImage_surjective a w
    exact ⟨z, rfl⟩
  · rintro ⟨w, rfl⟩
    exact ⟨linearMap (intertwinerToImage a) w, rfl⟩

end ClassicalFPP.ProperThetaStableParabolic

namespace ClassicalFPP.GKModule.InvariantHermitianForm

open WithConv

universe u

variable {A B g : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : PairCoordinates A g} {Q : PairCoordinates B g}
  (r : PairCoordinates.CompactRestriction P Q) {γP : PairConjugation P} {γQ : PairConjugation Q}
  {Y : GKModule.{u} P}

/-- An invariant Hermitian form for the restricted action is invariant for
the original action if the coordinate restriction is an isomorphism. -/
def ofBijectiveCompactRestriction (hr : Function.Bijective r.coordinate)
    (hLie : ∀ x, γP.lie x = γQ.lie x)
    (hCoord : ∀ c, r.coordinate (γP.coordinate.equiv c) = γQ.coordinate.equiv (r.coordinate c))
    (H : (restrictCompact r Y).InvariantHermitianForm γQ) : Y.InvariantHermitianForm γP where
  toForm := H.toForm
  hermitian := H.hermitian
  lieInvariant x v w := by
    rw [hLie x]
    exact H.lieInvariant x v w
  compactInvariant p v w := by
    let e := BialgEquiv.ofBijective r.coordinate hr
    let q : WithConv (B →ₐ[ℂ] ℂ) := toConv (p.ofConv.comp e.symm.toBialgHom.toAlgHom)
    have hq : q.ofConv.comp r.coordinate.toAlgHom = p.ofConv := by
      apply AlgHom.ext
      intro c
      exact congrArg p.ofConv (e.symm_apply_apply c)
    have hq' : (γQ.coordinate.point q).ofConv.comp r.coordinate.toAlgHom =
        (γP.coordinate.point p).ofConv := by
      apply AlgHom.ext
      intro c
      change star (q.ofConv (γQ.coordinate.equiv (r.coordinate c))) =
        star (p.ofConv (γP.coordinate.equiv c))
      rw [← hCoord]
      exact congrArg star (DFunLike.congr_fun hq (γP.coordinate.equiv c))
    simpa only [restrictCompact_atPoint, hq, hq'] using! H.compactInvariant q v w

end ClassicalFPP.GKModule.InvariantHermitianForm

namespace ClassicalFPP.ProperThetaStableParabolic

open WithConv

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  (Z : GKModule.{u} Q.leviPair)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "L" => Q.normalizedLevi Z
local notation "I" => Q.oppositeInducedPair (L)
local notation "j" => compactLieInducedGenerator Q.oppositeParabolic (Q.normalizedOppositeAction Z)
local notation "a" => Q.normalizedOppositeToCoinduced Z
local notation "R" => zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
  Q.restriction.toCoalgHom.toLinearMap
local notation "Res" => restrictCompactFunctor Q.compactPairRestriction

/-- The counit-normalized Hermitian form on opposite induction descends
to the ordinary comparison image. -/
theorem exists_ordinaryComparisonImageForm_of_counit
    (hB : AlgebraicPointsSeparate B) (hreal : P.AdjointDefinedOverReal)
    (b : Z.InvariantHermitianForm (Q.leviPairConjugation hreal))
    (H : (I).InvariantHermitianForm (Q.ambientPairConjugation hreal))
    (hcoeff : ∀ (v : Z.V) (x : (I).V), H.toForm (j v) x = b.toForm v (Q.comparisonCounit (L) x)) :
    let p := intertwinerToImage (a)
    ∃ H' : (intertwinerImage (a)).InvariantHermitianForm (Q.ambientPairConjugation hreal),
      ∀ v w : (I).V, H'.toForm (linearMap p v) (linearMap p w) = H.toForm v w := by
  let p := intertwinerToImage (a)
  obtain ⟨G, _, hG⟩ := Q.exists_normalizedOppositeHermitian_factorization hreal hB Z b H hcoeff
    (Q.normalizedCoinduced.{u, u, u} Z) (Q.normalizedCoinductionCounit Z)
    (Q.normalizedCoinductionCounit_intertwines Z) (a) (Q.normalizedOppositeToCoinduced_counit Z)
  change (a) ≫ G = H.toDualMorphism hB Q.ambient_preservesBracket at hG
  have hvanish (x : (I).V) (hx : linearMap p x = 0) (y : (I).V) : H.toForm x y = 0 := by
    have hx' : linearMap (a) x = 0 :=
      (SetLike.ext_iff.mp (ker_intertwinerToImage (a)) x).mp hx
    have hz := LinearMap.congr_fun (congrArg linearMap hG) x
    rw [linearMap_comp, LinearMap.comp_apply, hx', map_zero] at hz
    rw [← H.hermitian.eq y x, ← H.toDualMorphism_evaluation hB Q.ambient_preservesBracket y x,
      ← hz, map_zero, LinearMap.zero_apply, map_zero]
  obtain ⟨H', hH', _⟩ := H.exists_descendedForm p (intertwinerToImage_surjective (a)) hvanish
  exact ⟨H', hH'⟩

/-- The restriction of the comparison form to the inducing vectors is
the original Levi form. -/
theorem exists_ordinaryComparisonImageForm
    (hB : AlgebraicPointsSeparate B) (hreal : P.AdjointDefinedOverReal)
    (b : Z.InvariantHermitianForm (Q.leviPairConjugation hreal)) :
    let p := intertwinerToImage (a)
    ∃ H : (intertwinerImage (a)).InvariantHermitianForm (Q.ambientPairConjugation hreal),
      ∀ v w : Z.V, H.toForm (linearMap p (j v)) (linearMap p (j w)) = b.toForm v w := by
  let p := intertwinerToImage (a)
  obtain ⟨H, hcoeff, _⟩ := Q.exists_normalizedOppositeAlgebraicHermitian_with_counit Z hreal b
  obtain ⟨H', hH'⟩ := Q.exists_ordinaryComparisonImageForm_of_counit Z hB hreal b H hcoeff
  exact ⟨H', fun v w ↦ (hH' (j v) (j w)).trans ((hcoeff v (j w)).trans
    (congrArg (b.toForm v) (Q.comparisonCounit_generator (L) w)))⟩

variable (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)

local notation "K" => Q.compactLieAtLeviGroup hC
local notation "ResK" => restrictLieFunctor P.k.incl
  (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)
local notation "ResM" => restrictLieFunctor P.k.incl
  (Q.compactLieAtLeviGroup_inclusion hC) (Q.compactLieAtLeviGroup_adjoint hC)
local notation "ResB" => restrictCompactFunctor (Q.compactLiePairRestriction hC)
local notation "RK" => zuckermanDerived (P.compactLiePair_preservesBracket hC)
  (Q.compactLieAtLeviGroup_preservesBracket hC) Q.restriction.toCoalgHom.toLinearMap
local notation "S" => Q.oppositeInducedCompactSubmodule hC Z

set_option maxHeartbeats 650000 in
/-- In compact degree zero the inverse ambient evaluation takes every
inducing vector into the image of compact induction on the submodule
generated by the inducing vectors. -/
private theorem degreeZeroInducingVector_mem_actualBottomLayer
    (hcoord : Function.Bijective Q.restriction) (hdeg : Q.degree = 0)
    (s : ℂ) (hs : ∀ v, (L).action Q.gradingInLevi v = s • v)
    (η : (R Q.degree) ⋙ (Res) ≅ 𝟭 (GKModule.{u} Q.ambientPair)) (v : Z.V) :
    linearMap ((R Q.degree).map (a)) (linearMap (η.inv.app (I)) (j v)) ∈
      LinearMap.range (linearMap (Q.rightCohomologicalInductionBottomLayerMap hC Z hB)) := by
  let i : (S).asGKModule ⟶ (ResM).obj (I) := ofMap (S).inclusion (S).inclusion_intertwines
  let E := Q.zuckermanDerived_compactLieIso hC hB Q.degree
  let ε : (RK Q.degree) ⋙ (ResB) ≅ 𝟭 (GKModule.{u} (K)) := by
    rw [hdeg]
    exact derivedZuckermanZeroRestrictionIso_of_coordinate_bijective
      (Q.compactLiePairRestriction hC) (P.compactLiePair_preservesBracket hC)
      (Q.compactLieAtLeviGroup_preservesBracket hC) hcoord
  let u := linearMap (η.inv.app (I)) (j v)
  let z := linearMap (E.hom.app (I)) u
  let y := linearMap (ε.hom.app ((ResM).obj (I))) z
  obtain ⟨t, ht⟩ := Q.exists_compactLeviTangent_grading hC
  let k := (K).inclusion t
  have hk : (k : 𝔤) = Q.grading :=
    (DFunLike.congr_fun (Q.compactLieAtLeviGroup_inclusion hC) t).trans ht
  have hu : ((R Q.degree).obj (I)).action (Q.grading : 𝔤) u = s • u := by
    exact map_action_eq_smul (η.inv.app (I)) (Q.grading : 𝔤)
      (Q.normalizedOppositeGenerator_grading Z s hs v)
  have hz : ((RK Q.degree).obj ((ResM).obj (I))).action k z = s • z := by
    have huk : ((R Q.degree).obj (I)).action (k : 𝔤) u = s • u := by rw [hk, hu]
    exact map_action_eq_smul (E.hom.app (I)) k huk
  have hy : (I).action (Q.grading : 𝔤) y = s • y := by
    have hyk : (I).action (k : 𝔤) y = s • y :=
      map_action_eq_smul (ε.hom.app ((ResM).obj (I))) k hz
    exact hk ▸ hyk
  letI := (I).coaction
  let T := CompactHecke.comoduleAction (I).V (toConv (tangentFunctional B t))
  have hd : T y = (I).action (Q.grading : 𝔤) y := by
    have he := LinearMap.congr_fun ((I).differential t) y
    change (I).action (Q.ambientPair.inclusion t) y = T y at he
    rw [ht] at he
    exact he.symm
  obtain ⟨w, hw⟩ := (Q.oppositeInducedCompactSubmodule_contains_lowest_grading
      hC Z t ht s hs).2 s le_rfl (Module.End.mem_eigenspace_iff.mpr (hd.trans hy))
  let x := linearMap (ε.inv.app (S).asGKModule) w
  have hx : linearMap ((RK Q.degree).map i) x = z := by
    apply injective_of_mono (ε.hom.app ((ResM).obj (I)))
    have he := LinearMap.congr_fun (congrArg linearMap (ε.hom.naturality i)) x
    have hinv := LinearMap.congr_fun (congrArg linearMap (ε.app (S).asGKModule).inv_hom_id) w
    change linearMap (ε.hom.app ((ResM).obj (I))) (linearMap ((RK Q.degree).map i) x) =
      linearMap i (linearMap (ε.hom.app (S).asGKModule) x) at he
    change linearMap (ε.hom.app (S).asGKModule) x = w at hinv
    exact he.trans ((congrArg (linearMap i) hinv).trans hw)
  refine ⟨x, ?_⟩
  have hn := LinearMap.congr_fun (congrArg linearMap (E.hom.naturality (a))) u
  change linearMap (E.hom.app _) (linearMap ((R Q.degree).map (a)) u) =
    linearMap ((RK Q.degree).map ((ResM).map (a))) z at hn
  apply injective_of_mono (E.hom.app _)
  change linearMap ((RK Q.degree).map (i ≫ (ResM).map (a)) ≫ (E.app _).inv ≫ (E.app _).hom) x =
    linearMap (E.hom.app _) (linearMap ((R Q.degree).map (a)) u)
  rw [Iso.inv_hom_id, Category.comp_id, Functor.map_comp, linearMap_comp]
  exact (congrArg (linearMap ((RK Q.degree).map ((ResM).map (a)))) hx).trans hn.symm

/-- The degree-zero comparison takes the inducing coefficient injectively
into the actual bottom layer, compatibly with the normalized compact
Levi coaction and evaluation at the enveloping unit. -/
theorem exists_degreeZeroComparisonImageEmbedding
    (hconn : ∀ e : A, e * e = e → e = 0 ∨ e = 1) (hdeg : Q.degree = 0)
    (s : ℂ) (hs : ∀ v, (L).action Q.gradingInLevi v = s • v) :
    let f := (R Q.degree).map (a)
    let Y := intertwinerImage f
    ∃ (e : (Res).obj Y ≅ intertwinerImage (a)) (J : Z.V →ₗ[ℂ] Y.V),
      Function.Injective J ∧ LinearMap.range J = (Y.action (Q.grading : 𝔤)).eigenspace s ∧
      J.rTensor B ∘ₗ (L).coact = ((Res).obj Y).coact.comp J ∧
      (∀ v, (linearImage f).inclusion (J v) ∈
        LinearMap.range (linearMap (Q.rightCohomologicalInductionBottomLayerMap hC Z hB))) ∧
      ∀ v, linearMap e.hom (J v) = linearMap (intertwinerToImage (a)) (j v) := by
  let f := (R Q.degree).map (a)
  let Y := intertwinerImage f
  have hex (n : ℕ) (hn : n = 0) :
      ∃ (η : (R n) ⋙ (Res) ≅ 𝟭 (GKModule.{u} Q.ambientPair))
        (e : (Res).obj (intertwinerImage ((R n).map (a))) ≅ intertwinerImage (a)),
        (Res).map (intertwinerToImage ((R n).map (a))) ≫ e.hom =
          η.hom.app (I) ≫ intertwinerToImage (a) := by
    subst n
    obtain ⟨e, he⟩ := Q.exists_degreeZeroComparisonImageIso hC hconn hdeg Z
    exact ⟨Q.degreeZeroDerivedZuckermanRestrictionIso hC hconn hdeg, e, he⟩
  obtain ⟨η, e, he⟩ := hex Q.degree hdeg
  have hcoord : Function.Bijective Q.restriction :=
    ⟨Q.restriction_injective_of_degree_zero hC hconn hdeg, Q.restriction_surjective⟩
  let J : Z.V →ₗ[ℂ] Y.V :=
    (linearMap (intertwinerToImage f)).comp ((linearMap (η.inv.app (I))).comp (j))
  have hJ (v : Z.V) : linearMap e.hom (J v) = linearMap (intertwinerToImage (a)) (j v) := by
    have hv := LinearMap.congr_fun (congrArg linearMap he) (linearMap (η.inv.app (I)) (j v))
    have hi := LinearMap.congr_fun (congrArg linearMap (η.app (I)).inv_hom_id) (j v)
    change linearMap (η.hom.app (I)) (linearMap (η.inv.app (I)) (j v)) = j v at hi
    exact hv.trans (congrArg (linearMap (intertwinerToImage (a))) hi)
  have hleft (v : Z.V) :
      Q.normalizedCoinductionCounit Z (linearMap (a) (j v)) = v :=
    (LinearMap.congr_fun (Q.normalizedOppositeToCoinduced_counit Z) (j v)).trans
      (Q.comparisonCounit_generator (L) v)
  have hje (v : Z.V) : Y.action (Q.grading : 𝔤) (J v) = s • J v :=
    map_action_eq_smul (intertwinerToImage f) (Q.grading : 𝔤)
      (map_action_eq_smul (η.inv.app (I)) (Q.grading : 𝔤)
        (Q.normalizedOppositeGenerator_grading Z s hs v))
  have hsurj :
      (Y.action (Q.grading : 𝔤)).eigenspace s ≤ LinearMap.range J := by
    intro y hy
    let C₀ := Q.normalizedCoinduced.{u, u, u} Z
    let i : intertwinerImage (a) ⟶ C₀ :=
      ofMap (linearImage (a)).inclusion (linearImage (a)).inclusion_intertwines
    let v := linearMap i (linearMap e.hom y)
    have hv : C₀.action (Q.grading : 𝔤) v = s • v :=
      map_action_eq_smul i (Q.grading : 𝔤)
        (map_action_eq_smul e.hom (Q.grading : 𝔤) (v := y) (Module.End.mem_eigenspace_iff.mp hy))
    obtain ⟨t, ht⟩ := Q.exists_compactLeviTangent_grading hC
    letI := C₀.coaction
    let T : Module.End ℂ C₀.V := coactComponent (tangentFunctional B t)
    have hA : C₀.action (Q.grading : 𝔤) = T :=
      ht ▸ C₀.differential t
    have hv' : v ∈ T.eigenspace s :=
      Module.End.mem_eigenspace_iff.mpr ((LinearMap.congr_fun hA.symm v).trans hv)
    have hc := (Q.normalizedCoinduced_lowest_grading Z t ht s hs).2.2 s le_rfl v hv'
    let w := Q.normalizedCoinductionCounit Z v
    refine ⟨w, injective_of_mono e.hom ?_⟩
    apply Subtype.ext
    exact (congrArg Subtype.val (hJ w)).trans hc
  have hrange : LinearMap.range J = (Y.action (Q.grading : 𝔤)).eigenspace s :=
    le_antisymm (fun _ ⟨v, hv⟩ ↦ hv ▸ Module.End.mem_eigenspace_iff.mpr (hje v)) hsurj

  refine ⟨e, J, ?_, hrange, ?_, ?_, hJ⟩
  · intro v w hv
    have hvw := congrArg Subtype.val ((hJ v).symm.trans ((congrArg (linearMap e.hom) hv).trans (hJ w)))
    exact (hleft v).symm.trans ((congrArg (Q.normalizedCoinductionCounit Z) hvw).trans (hleft w))
  · exact postcompose_coaction ((Res).map (intertwinerToImage f)) (L).coaction _
      (postcompose_coaction (η.inv.app (I)) (L).coaction (j) (Q.oppositeGenerator_rational (L)))
  · intro v
    exact Q.degreeZeroInducingVector_mem_actualBottomLayer Z hC hB hcoord hdeg s hs η v




/-- In compact degree zero the selected constituent carries one form
realizing the full inducing form through the actual bottom-layer image. -/
theorem exists_degreeZeroSelectedForm
    (hconn : ∀ e : A, e * e = e → e = 0 ∨ e = 1) (hdeg : Q.degree = 0)
    (hZ : Z.IsIrreducible) (s : ℂ) (hs : ∀ v, (L).action Q.gradingInLevi v = s • v)
    {V : Type u} [AddCommGroup V] [Module ℂ V] (X : HarishChandraAction P V) (hX : X.IsIrreducible)
    (δ : CompactType A₀)
    (hocc : δ.Occurs (intertwinerImage ((R Q.degree).map (a))).coaction)
    (hselect : ∀ Y : GKModule.{u} P.pairCoordinates, Y.IsIrreducible →
      GKModule.IsSubquotient Y (Q.rightCohomologicalInduction Q.degree Z) →
      δ.Occurs Y.coaction → Nonempty (X.toGKModule ≅ Y))
    (hreal : P.AdjointDefinedOverReal) :
    ∃ (S₀ : BottomLayerSubquotient Q Z X) (J : Z.V →ₗ[ℂ] V),
      Function.Injective (linearMap S₀.quotient) ∧ Function.Injective J ∧
      LinearMap.range J = (X.toGKModule.action (Q.grading : 𝔤)).eigenspace s ∧
      J.rTensor B ∘ₗ (L).coact = ((Res).obj X.toGKModule).coact.comp J ∧
      (∀ v, J v ∈ S₀.bottomLayerImage hC hB) ∧
      ∀ (b : Z.InvariantHermitianForm (Q.leviPairConjugation hreal)), b.toForm.Nondegenerate →
        ∃ H : X.toGKModule.InvariantHermitianForm (P.pairCoordinatesConjugation hreal),
          H.toForm.Nondegenerate ∧ ∀ v w, H.toForm (J v) (J w) = b.toForm v w := by
  let f := (R Q.degree).map (a)
  let Y := intertwinerImage f
  let i : Y ⟶ Q.rightCohomologicalInduction Q.degree Z :=
    ofMap (linearImage f).inclusion (linearImage f).inclusion_intertwines
  have hi : Function.Injective (linearMap i) := Subtype.val_injective
  have hY : Y.IsIrreducible := by
    change (intertwinerImage ((R Q.degree).map (a))).IsIrreducible
    exact (congrArg (fun n ↦ (intertwinerImage ((R n).map (a))).IsIrreducible) hdeg).mpr
      (Q.degreeZeroComparisonImage_isIrreducible hC hconn hdeg Z hZ s hs)
  obtain ⟨e⟩ := hselect Y hY ⟨Y, i, 𝟙 Y, hi, fun _ ↦ ⟨_, rfl⟩⟩ hocc
  let S₀ : BottomLayerSubquotient Q Z X := ⟨Y, i, e.inv, hi, surjective_of_epi e.inv⟩
  obtain ⟨e₀, J₀, hj, hrange, hcol, hbottom, hcoeff⟩ :=
    Q.exists_degreeZeroComparisonImageEmbedding Z hC hB hconn hdeg s hs
  let J := (linearMap e.inv).comp J₀
  refine ⟨S₀, J, injective_of_mono e.inv, (injective_of_mono e.inv).comp hj, ?_, ?_, ?_, fun b hb ↦ ?_⟩
  · apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      have hv : J₀ v ∈ (Y.action (Q.grading : 𝔤)).eigenspace s := hrange ▸ ⟨v, rfl⟩
      apply Module.End.mem_eigenspace_iff.mpr
      exact map_action_eq_smul e.inv (Q.grading : 𝔤) (v := J₀ v) (Module.End.mem_eigenspace_iff.mp hv)
    · intro v hv
      have hv' : linearMap e.hom v ∈ (Y.action (Q.grading : 𝔤)).eigenspace s := by
        apply Module.End.mem_eigenspace_iff.mpr
        exact map_action_eq_smul e.hom (Q.grading : 𝔤) (v := v) (Module.End.mem_eigenspace_iff.mp hv)
      obtain ⟨w, hw⟩ := hrange.symm ▸ hv'
      exact ⟨w, (congrArg (linearMap e.inv) hw).trans
        (LinearMap.congr_fun (congrArg linearMap e.hom_inv_id) v)⟩
  · exact postcompose_coaction ((Res).map e.inv) (L).coaction J₀ hcol
  · intro v
    exact Submodule.mem_map.mpr ⟨J₀ v, hbottom v, rfl⟩
  obtain ⟨H₀, hH₀⟩ := Q.exists_ordinaryComparisonImageForm Z hB hreal b
  have hcoord : Function.Bijective Q.restriction :=
    ⟨Q.restriction_injective_of_degree_zero hC hconn hdeg, Q.restriction_surjective⟩
  let HY : Y.InvariantHermitianForm (P.pairCoordinatesConjugation hreal) :=
    InvariantHermitianForm.ofBijectiveCompactRestriction Q.compactPairRestriction hcoord
      (γQ := Q.ambientPairConjugation hreal)
      (fun _ ↦ rfl) (fun c ↦ (Q.compactLeviCoordinateConjugation_apply hreal c).symm)
      (H₀.pullback e₀.hom)
  let H := HY.pullback e.hom
  have he (v : Z.V) : linearMap e.hom (J v) = J₀ v :=
    LinearMap.congr_fun (congrArg linearMap e.inv_hom_id) (J₀ v)
  have hJ (v w : Z.V) : H.toForm (J v) (J w) = b.toForm v w := by
    change H₀.toForm (linearMap e₀.hom (linearMap e.hom (J v)))
      (linearMap e₀.hom (linearMap e.hom (J w))) = b.toForm v w
    rw [he, he, hcoeff, hcoeff]
    exact hH₀ v w
  have hH : H.toForm ≠ 0 := by
    intro hz
    letI := hZ.1
    obtain ⟨v, hv⟩ := exists_ne (0 : Z.V)
    apply hv
    apply hb.1 v
    intro w
    rw [← hJ, hz, LinearMap.zero_apply, LinearMap.zero_apply]
  exact ⟨H, InvariantHermitianForm.nondegenerate_of_irreducible_pair
    hC P.preservesBracket (show X.toGKModule.IsIrreducible from hX) H hH, hJ⟩

end ClassicalFPP.ProperThetaStableParabolic
