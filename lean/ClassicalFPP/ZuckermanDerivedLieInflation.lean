import ClassicalFPP.ParabolicCoinductionSplitLie
import ClassicalFPP.ZuckermanDerived
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

noncomputable section

set_option quotPrecheck false

open CategoryTheory CategoryTheory.Limits ClassicalFPP.LieCochain ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.Representations

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  {G : GKCoordinates A g} [G.Presentation] {G₀ : GKCoordinates B g} [G₀.Presentation]
  {L : GKCoordinates A l} [L.Presentation] {L₀ : GKCoordinates B l} [L₀.Presentation]
  (r : GKCoordinates.CompactRestriction G G₀) (s : GKCoordinates.CompactRestriction L L₀)
  (hrs : r.coordinate = s.coordinate)
  (hG : EnvelopingCoaction.PreservesBracket G.adjoint)
  (hL : EnvelopingCoaction.PreservesBracket L.adjoint)
  (p : g →ₗ⁅ℂ⁆ l) (pi : p.comp G.inclusion = L.inclusion)
  (pa : p.toLinearMap.rTensor A ∘ₗ G.adjoint.coact = L.adjoint.coact ∘ₗ p.toLinearMap)
  (pi₀ : p.comp G₀.inclusion = L₀.inclusion)
  (pa₀ : p.toLinearMap.rTensor B ∘ₗ G₀.adjoint.coact = L₀.adjoint.coact ∘ₗ p.toLinearMap)
  (j : l →ₗ⁅ℂ⁆ g) (ji : j.comp L.inclusion = G.inclusion)
  (ja : j.toLinearMap.rTensor A ∘ₗ L.adjoint.coact = G.adjoint.coact ∘ₗ j.toLinearMap)
  (pj : ∀ x, p (j x) = x) (hA : AlgebraicPointsSeparate A)

local notation "c" => r.coordinate.toCoalgHom.toLinearMap
local notation "d" => s.coordinate.toCoalgHom.toLinearMap
local notation "ΓG" => zuckermanFunctor (Q := G₀) hG c
local notation "ΓL" => zuckermanFunctor (Q := L₀) hL d
local notation "I" => restrictLieFunctor p pi pa
local notation "I₀" => restrictLieFunctor p pi₀ pa₀

set_option backward.isDefEq.respectTransparency false in
include hrs j ji ja pj hA in
/-- The vector map of the Zuckerman counit survives inflation of the
Lie action through a split quotient. -/
private theorem inflated_isZuckerman (Z : Representations.{u} L₀) :
    IsZuckerman c ((I₀).obj Z) ((I).obj ((ΓL).obj Z)) (Z.zuckermanCounit hL d) := by
  let e := Z.zuckermanCounit hL d
  let W := (ΓL).obj Z
  have hZ := Z.isZuckerman_zuckermanModule hL d
  have hcd : c = d := congrArg (fun f : A →ₐc[ℂ] B ↦ f.toCoalgHom.toLinearMap) hrs
  refine ⟨⟨fun x v ↦ hZ.1.1 (p x) v, ?_⟩, ?_⟩
  · change ((I₀).obj Z).coact.comp e = (TensorProduct.map e c).comp ((I).obj W).coact
    rw [restrictLieFunctor_coact p pi₀ pa₀ Z, restrictLieFunctor_coact p pi pa W, hcd]
    exact hZ.1.2
  · intro Y f hf
    let Y₀ := inflate j ji ja Y
    have hf₀ : IntertwinesRestriction LieHom.id d Y₀ Z f := by
      refine ⟨fun x v ↦ ?_, ?_⟩
      · have h := hf.1 (j x) v
        change f (Y.action (j x) v) = Z.action (p (j x)) (f v) at h
        rw [pj] at h
        exact h
      · rw [← hcd]
        simpa only [Y₀, inflate_coact, restrictLieFunctor_coact] using hf.2
    obtain ⟨u, ⟨hu, he⟩, huniq⟩ := hZ.2 Y₀ f hf₀
    let T := kerActionSubmodule p pa hA Y
    let T₀ := inflate j ji ja T.asGK
    have hi : T₀.Intertwines Y₀ T.inclusion :=
      ⟨fun x v ↦ T.inclusion_intertwines.1 (j x) v, by
        simpa only [T₀, Y₀, inflate_coact] using T.inclusion_intertwines.2⟩
    let ρ := Y.action.toLinearMap.comp p.toLinearMap.ker.subtype
    have hkillRelations (v : Y.V) (hv : v ∈ actionCoinvariantRelations ρ) : f v = 0 := by
      induction hv using Submodule.iSup_induction' with
      | zero => exact map_zero f
      | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
      | mem x y hy =>
        obtain ⟨z, rfl⟩ := hy
        change f (Y.action x z) = 0
        have heq : f (Y.action x z) = Z.action (p (x : g)) (f z) := hf.1 (x : g) z
        exact heq.trans (by rw [show p (x : g) = 0 from x.property, map_zero, LinearMap.zero_apply])
    have hzero : f.comp T.inclusion = 0 :=
      LinearMap.ext fun v ↦ hkillRelations v.val v.property
    obtain ⟨_, _, hT⟩ := hZ.2 T₀ 0 ⟨fun _ _ ↦ by rw [LinearMap.zero_apply,LinearMap.zero_apply,map_zero], by simp⟩
    have hεT : e.comp (u.comp T.inclusion) = 0 :=
      (LinearMap.comp_assoc T.inclusion u e).symm.trans
        ((congrArg (fun m : Y.V →ₗ[ℂ] Z.V ↦ m.comp T.inclusion) he).trans hzero)
    have hzeroW : T₀.Intertwines W (0 : T₀.V →ₗ[ℂ] W.V) := by
      simpa only [linearMap_zero] using (morphism_intertwines (0 : T₀ ⟶ W))
    have hu₀ : u.comp T.inclusion = 0 :=
      (hT _ ⟨intertwines_comp hu hi, hεT⟩).trans
        (hT 0 ⟨hzeroW, LinearMap.comp_zero e⟩).symm
    have hkill (x : g) (hx : p x = 0) (v : Y.V) : u (Y.action x v) = 0 :=
      LinearMap.congr_fun hu₀ ⟨Y.action x v, kerAction_mem p Y x hx v⟩
    refine ⟨u, ⟨⟨fun x v ↦ ?_, by
      simpa only [Y₀, inflate_coact, restrictLieFunctor_coact] using hu.2⟩, he⟩, ?_⟩
    · let z := x - j (p x)
      have hz : p z = 0 := by rw [map_sub, pj, sub_self]
      have hx : x = j (p x) + z := by dsimp [z]; abel
      have h := hu.1 (p x) v
      change u (Y.action (j (p x)) v) = W.action (p x) (u v) at h
      change u (Y.action x v) = W.action (p x) (u v)
      have ha : Y.action x v = Y.action (j (p x)) v + Y.action z v :=
        (congrArg (fun y : g ↦ Y.action y v) hx).trans (by rw [map_add, LinearMap.add_apply])
      exact (congrArg (fun w : Y.V ↦ u w) ha).trans
        ((u.map_add _ _).trans ((congrArg₂ (· + ·) h (hkill z hz v)).trans (add_zero _)))
    · intro u' hu'
      apply huniq u'
      refine ⟨⟨fun x v ↦ ?_, by
        simpa only [Y₀, inflate_coact, restrictLieFunctor_coact] using hu'.1.2⟩, hu'.2⟩
      have h := hu'.1.1 (j x) v
      change u' (Y.action (j x) v) = W.action (p (j x)) (u' v) at h
      rw [pj] at h
      exact h

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
include hrs pj hA in
/-- Inflating the Lie action commutes with compact-finite induction
through the natural comparison preserving the counit. -/
def zuckermanInflationIso : (ΓL) ⋙ (I) ≅ (I₀) ⋙ (ΓG) := by
  let a := inflated_isZuckerman r s hrs hL p pi pa pi₀ pa₀ j ji ja pj hA
  let b (Z : Representations.{u} L₀) := ((I₀).obj Z).isZuckerman_zuckermanModule hG c
  refine NatIso.ofComponents (fun Z ↦ (a Z).iso (b Z)) ?_
  intro X Y f
  apply (b Y).hom_ext
  apply LinearMap.ext
  intro v
  let iX := linearMap ((a X).iso (b X)).hom
  let iY := linearMap ((a Y).iso (b Y)).hom
  let fL := linearMap ((ΓL).map f)
  let fG := linearMap ((ΓG).map ((I₀).map f))
  let gY := ((I₀).obj Y).zuckermanCounit hG c
  let gX := ((I₀).obj X).zuckermanCounit hG c
  have hY (w : ((ΓL).obj Y).V) : gY (iY w) = Y.zuckermanCounit hL d w :=
    LinearMap.congr_fun ((a Y).counit_iso_hom (b Y)) w
  have hX : gX (iX v) = X.zuckermanCounit hL d v :=
    LinearMap.congr_fun ((a X).counit_iso_hom (b X)) v
  have hLmap : Y.zuckermanCounit hL d (fL v) = linearMap f (X.zuckermanCounit hL d v) :=
    LinearMap.congr_fun ((X.isZuckerman_zuckermanModule hL d).counit_map
      (Y.isZuckerman_zuckermanModule hL d) f) v
  have hGmap : gY (fG (iX v)) = linearMap f (gX (iX v)) :=
    LinearMap.congr_fun ((b X).counit_map (b Y) ((I₀).map f)) (iX v)
  change gY (iY (fL v)) = gY (fG (iX v))
  exact (hY (fL v)).trans (hLmap.trans ((congrArg (linearMap f) hX).symm.trans hGmap.symm))

private theorem preservesHomology_restrictLie
    {K a b : Type u} [CommRing K] [Bialgebra ℂ K]
    [LieRing a] [LieAlgebra ℂ a] [LieRing b] [LieAlgebra ℂ b]
    {P : GKCoordinates K a} [P.Presentation] {Q : GKCoordinates K b} [Q.Presentation]
    (f : b →ₗ⁅ℂ⁆ a) (hf : f.comp Q.inclusion = P.inclusion)
    (hcoact : f.toLinearMap.rTensor K ∘ₗ Q.adjoint.coact = P.adjoint.coact ∘ₗ f.toLinearMap) :
    (restrictLieFunctor f hf hcoact).PreservesHomology := by
  apply Functor.preservesHomology_of_map_exact
  intro S hS
  apply (shortComplex_exact_iff_range (S.map (restrictLieFunctor f hf hcoact))).mpr
  change LinearMap.range (linearMap S.f) = LinearMap.ker (linearMap S.g)
  exact (shortComplex_exact_iff_range S).mp hS

section Derived

variable (hG₀ : EnvelopingCoaction.PreservesBracket G₀.adjoint)
  (hL₀ : EnvelopingCoaction.PreservesBracket L₀.adjoint)
  (ji₀ : j.comp L₀.inclusion = G₀.inclusion)
  (ja₀ : j.toLinearMap.rTensor B ∘ₗ L₀.adjoint.coact = G₀.adjoint.coact ∘ₗ j.toLinearMap)

local notation "J" => restrictLieFunctor j ji ja
local notation "J₀" => restrictLieFunctor j ji₀ ja₀

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
include hrs pj hA in
/-- The derived inflation comparison follows by restricting the
comparison of coresolutions along the Lie section. -/
def zuckermanDerivedInflationIso (n : ℕ)
    (hj : (J₀).PreservesInjectiveObjects)
    (ξ : (ΓG) ⋙ (J) ≅ (J₀) ⋙ (ΓL)) :
    zuckermanDerived hL hL₀ d n ⋙ (I) ≅
      (I₀) ⋙ zuckermanDerived hG hG₀ c n := by
  letI := enoughInjectives hG₀
  letI := enoughInjectives hL₀
  letI : (J₀).PreservesInjectiveObjects := hj
  letI : (I).PreservesHomology := preservesHomology_restrictLie p pi pa
  letI : (I₀).PreservesHomology := preservesHomology_restrictLie p pi₀ pa₀
  letI : (J).PreservesHomology := preservesHomology_restrictLie j ji ja
  letI : (J).Faithful := by
    constructor
    intro X Y f g h
    apply hom_ext
    exact congrArg (fun k : (J).obj X ⟶ (J).obj Y ↦ linearMap k) h
  letI : (J₀).PreservesHomology := preservesHomology_restrictLie j ji₀ ja₀
  letI : (I₀).PreservesMonomorphisms := by
    constructor
    intro X Y f hf
    letI := hf
    exact mono_of_injective _ (injective_of_mono f)
  let e : (I₀) ⋙ (J₀) ≅ 𝟭 _ := by
    refine NatIso.ofComponents (fun X ↦ ?_) ?_
    · refine isoOfLinearEquiv (LinearEquiv.refl ℂ X.V) ⟨?_, ?_⟩
      · intro x v
        change X.action (p (j x)) v = X.action x v
        rw [pj]
      · change X.coact ∘ₗ LinearMap.id =
          TensorProduct.map LinearMap.id LinearMap.id ∘ₗ ((J₀).obj ((I₀).obj X)).coact
        rw [TensorProduct.map_id, LinearMap.id_comp, LinearMap.comp_id]
        exact ((restrictLieFunctor_coact j ji₀ ja₀ ((I₀).obj X)).trans
          (restrictLieFunctor_coact p pi₀ pa₀ X)).symm
    · intro X Y f
      apply hom_ext
      apply LinearMap.ext
      intro v
      rfl
  letI : ((I₀) ⋙ (J₀)).IsEquivalence := Functor.isEquivalence_of_iso e.symm
  exact RightDerived.projectionIsoAfterRestriction (I) (I₀) (J) (J₀)
    (zuckermanInflationIso r s hrs hG hL p pi pa pi₀ pa₀ j ji ja pj hA) ξ n

include hrs pj hA in
def zuckermanDerivedInflationIsoObj (Z : Representations.{u} L₀) (n : ℕ)
    (hj : (J₀).PreservesInjectiveObjects)
    (ξ : (ΓG) ⋙ (J) ≅ (J₀) ⋙ (ΓL)) :
    (I).obj ((zuckermanDerived hL hL₀ d n).obj Z) ≅
      (zuckermanDerived hG hG₀ c n).obj ((I₀).obj Z) :=
  (zuckermanDerivedInflationIso r s hrs hG hL p pi pa pi₀ pa₀ j ji ja pj hA hG₀ hL₀ ji₀ ja₀
    n hj ξ).app Z

end Derived

end ClassicalFPP.Representations
