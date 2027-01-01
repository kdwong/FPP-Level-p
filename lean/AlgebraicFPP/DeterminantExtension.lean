import SharedGK.Modules.Basic
import AlgebraicFPP.ReflectionTwist
import AlgebraicFPP.RealOrthogonalData
import AlgebraicFPP.Coordinates

/-! Twisting a reflection extension and the prescribed compact type by the
same sign character preserves the form and transports its full isotypic spaces. -/

noncomputable section
open scoped Classical TensorProduct ComplexConjugate
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open Langlands.LinearAlgebraicGroups TauCeti.Comodule Module WithConv
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 470000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionNine
variable {G U V U' V' : Type*} [Group G] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V]
  [AddCommGroup U'] [Module ℂ U'] [AddCommGroup V'] [Module ℂ V']
  {μ : Representation ℂ G U} {τ : Representation ℂ G V}
  {μ' : Representation ℂ G U'} {τ' : Representation ℂ G V'} {χ : G → ℂ}


namespace Twisted

/-- Reverse a twist by a quadratic character. -/
def reverseSign (d : Twisted χ μ μ') (h : ∀ k, χ k * χ k = 1) : Twisted χ μ' μ where
  e := d.e.symm
  relation k x := by
    apply d.e.injective
    rw [d.e.apply_symm_apply,map_smul,d.relation,d.e.apply_symm_apply,smul_smul,h,one_smul]

/-- Pull the entire isotypic space back along a simultaneous twist. -/
theorem pull_isotypic (d : Twisted χ μ μ') (t : Twisted χ τ τ')
    {x : V'} (hx : x ∈ isotypic μ' τ') : t.e.symm x ∈ isotypic μ τ := by
  obtain ⟨z,rfl⟩ := hx
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add]; exact Submodule.add_mem _ ha hb
  | tmul f v =>
    let g := t.e.symm.toLinearMap.comp (f.toLinearMap.comp d.e.toLinearMap)
    have hg (w : U) : t.e (g w) = f (d.e w) := t.e.apply_symm_apply _
    have he (k : G) : g.comp (μ k) = (τ k).comp g := by
      apply LinearMap.ext
      intro w
      apply t.e.injective
      simp only [LinearMap.comp_apply,hg,d.relation,t.relation]
      rw [map_smul]
      exact congrArg (χ k • ·) (LinearMap.congr_fun (f.isIntertwining' k) (d.e w))
    refine ⟨(⟨g,he⟩ : μ.IntertwiningMap τ) ⊗ₜ[ℂ] d.e.symm v,?_⟩
    change g (d.e.symm v) = t.e.symm (f v)
    apply t.e.injective
    rw [hg,d.e.apply_symm_apply,t.e.apply_symm_apply]

end Twisted
end ClassicalFPP.SectionNine

namespace ClassicalFPP
open ABPTV RationalComodule

open CategoryTheory
attribute [local instance 100] LieRing.ofAssociativeRing
namespace ABPTV
namespace ReflectionPair
variable {A g l : Type} [CommRing A] [Bialgebra ℂ A]
  [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates A g} [R : P.Presentation] {A₁ : Type} [CommRing A₁] [HopfAlgebra ℝ A₁]
  {S : GKCoordinates (ℂ ⊗[ℝ] A₁) l} (L : S.Presentation)
  (C : ReflectionPair R.pair L.pair) (X : HC.{0} R.pair)

open SectionNine

private theorem sign_form {V : Type} [AddCommGroup V] [Module ℂ V]
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) {a : ℂ} (hs : a = 1 ∨ a = -1) (v w : V) :
    B (a • v) (a • w) = B v w := by
  rcases hs with h|h <;> simp [h]

/-- The determinant twist carries the same invariant form. If restriction
has two summands, the second coordinate changes sign. -/
theorem determinant_form (Z : HC.{0} L.pair) (hZ : Simple Z)
    (f : Representation.IntertwiningMap (Z.obj.compactAction.comp C.i) X.obj.compactAction)
    (hl : ∀ x v, f (Z.obj.lieAction x v) = X.obj.lieAction (C.p x) (f v))
    (he : Function.Bijective f ∨
      Function.Bijective fun v ↦ (f v,f (Z.obj.compactAction C.cosets.r v)))
    (Γ : PairConjugation S)
    (hd : ∀ k, C.cosets.det (L.conjugatedPoint Γ k) = C.cosets.det k)
    (B : (inCoordinates L Z).InvariantHermitianForm Γ) (hnd : B.toForm.Nondegenerate) :
    ∃ (Y : HC.{0} L.pair) (b : Representation.IntertwiningMap
        (Y.obj.compactAction.comp C.i) X.obj.compactAction),
      Simple Y ∧ (∀ x v, b (Y.obj.lieAction x v) = X.obj.lieAction (C.p x) (b v)) ∧
      (Function.Bijective b ∨
        Function.Bijective fun v ↦ (b v,b (Y.obj.compactAction C.cosets.r v))) ∧
      ∃ (D : (inCoordinates L Y).InvariantHermitianForm Γ)
        (t : Twisted C.cosets.det Y.obj.compactAction Z.obj.compactAction),
        D.toForm.Nondegenerate ∧ ∀ v w, D.toForm v w = B.toForm (t.e v) (t.e w) := by
  obtain ⟨χ,hχ,hk⟩ := C.sign_character
  let T := GK.twisted χ Z.obj
  have hs : Simple T := (simple_obj_iff (GK.twistEquivalence χ).functor Z.obj).mpr
    ((HC.simple_iff Z).mp hZ)
  have ht (k : L.K) (v : Z.obj.V) : T.compactAction k v =
      C.cosets.det k • Z.obj.compactAction k v := by
    rw [show T.compactAction k v = _ from GK.twisted_compactAction χ Z.obj k v,hk]
  let b : Representation.IntertwiningMap (T.compactAction.comp C.i) X.obj.compactAction :=
    ⟨f.toLinearMap,fun k ↦ LinearMap.ext fun v ↦ by
      change f (T.compactAction (C.i k) v) = X.obj.compactAction k (f v)
      rw [ht,C.cosets.positive,one_smul]
      exact LinearMap.congr_fun (f.isIntertwining' k) v⟩
  have he' : Function.Bijective b ∨
      Function.Bijective fun v ↦ (b v,b (T.compactAction C.cosets.r v)) := by
    rcases he with h|h
    · exact Or.inl h
    right
    have hn (v : T.V) : b (T.compactAction C.cosets.r v) =
        -f (Z.obj.compactAction C.cosets.r v) := by
      rw [ht,C.cosets.negative,neg_one_smul,map_neg]
      rfl
    let e := Equiv.prodCongr (Equiv.refl X.obj.V) (Equiv.neg X.obj.V)
    rw [show (fun v ↦ (b v,b (T.compactAction C.cosets.r v))) =
      e ∘ (fun v ↦ (f v,f (Z.obj.compactAction C.cosets.r v))) from
        funext fun v ↦ Prod.ext rfl (hn v)]
    exact e.bijective.comp h
  have hi : Function.Injective fun v ↦ (b v,b (T.compactAction C.cosets.r v)) := by
    rcases he' with h|h
    · exact fun _ _ e ↦ h.1 (congrArg Prod.fst e)
    · exact h.1
  have hm := finite (P := P) (R := R) C X T b hi
  have hhc := (isHarishChandraModule_iff_of_simple L.pair _ _ ((GK.simple_iff T).mp hs)).mpr
    ⟨T.isGK,hm⟩
  let Y : HC.{0} L.pair := ⟨T,T.isHC_iff.mpr hhc⟩
  refine ⟨Y,b,(HC.simple_iff Y).mpr hs,?_,he',?_⟩
  · intro x v
    change f ((GK.twisted χ Z.obj).lieAction x v) = X.obj.lieAction (C.p x) (f v)
    rw [GK.twisted_lieAction,hχ]
    simpa using hl x v
  have hlie (x : l) (v : Y.obj.V) : Y.obj.lieAction x v = Z.obj.lieAction x v := by
    change (GK.twisted χ Z.obj).lieAction x v = _
    rw [GK.twisted_lieAction,hχ]
    simp
  let D : (inCoordinates L Y).InvariantHermitianForm Γ :=
    { toForm := B.toForm
      hermitian := B.hermitian
      lieInvariant := by
        intro x v w
        change B.toForm (Y.obj.lieAction x v) w = B.toForm v (-Y.obj.lieAction (Γ.lie x) w)
        rw [hlie,hlie]
        exact B.lieInvariant x v w
      compactInvariant := by
        apply (L.compact_hermitian_iff Γ Y _).mpr
        intro k v w
        change B.toForm (T.compactAction (L.conjugatedPoint Γ k) v) (T.compactAction k w) = _
        rw [ht,ht,hd]
        have h := (L.compact_hermitian_iff Γ Z _).mp B.compactInvariant k v w
        exact (sign_form B.toForm (C.cosets.signs k) _ _).trans h }
  exact ⟨D,⟨LinearEquiv.refl ℂ Z.obj.V,ht⟩,hnd,fun _ _ ↦ rfl⟩

end ReflectionPair
end ABPTV
end ClassicalFPP
