import ClassicalFPP.PairTensorFoldLieCoordinates

/-! Finite tensor coordinates with a prescribed terminal coefficient. -/

noncomputable section

open ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

variable {B g : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation]

/-- Ordered tensor product of a nonempty family, with its last
representation retained as the terminal coefficient. -/
abbrev nonemptyPairTensor {r : ℕ} (X : Fin (r + 1) → Representations.{0} P) : Representations P :=
  (List.ofFn (fun i : Fin r ↦ X i.castSucc)).foldr Representations.rationalTensorProduct (X (Fin.last r))

/-- The full tensor with a prescribed terminal coefficient is identified
with the indexed tensor product. The comparison intertwines both a
compact point and the infinitesimal action whenever the factor
comparisons do. -/
def nonemptyPairTensorEquivariantCoordinates {r : ℕ} (X : Fin (r + 1) → Representations.{0} P)
    (V : Fin (r + 1) → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (e : ∀ i, (X i).V ≃ₗ[ℂ] V i) :
    { E : (nonemptyPairTensor X).V ≃ₗ[ℂ] (⨂[ℂ] i, V i) //
      (∀ (p : B →ₐ[ℂ] ℂ) (f : ∀ i, Module.End ℂ (V i)),
        (∀ i v, e i (atPoint p (X i).coaction v) = f i (e i v)) →
        E.toLinearMap.comp (atPoint p (nonemptyPairTensor X).coaction) =
          (PiTensorProduct.map f).comp E.toLinearMap) ∧
      ∀ (d : ∀ i, g →ₗ[ℂ] Module.End ℂ (V i)),
        (∀ i x v, e i ((X i).action x v) = d i x (e i v)) →
        ∀ x v, E ((nonemptyPairTensor X).action x v) = piTensorProductDifferential d x (E v) } := by
  induction r with
  | zero =>
    let : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    let L := PiTensorProduct.subsingletonEquiv (R := ℂ) (s := V) (0 : Fin 1)
    refine ⟨(e 0).trans L.symm, ?_, ?_⟩
    · intro p f h
      apply LinearMap.ext
      intro v
      change L.symm (e 0 (atPoint p (X 0).coaction v)) =
        PiTensorProduct.map f (L.symm (e 0 v))
      rw [h 0]
      dsimp only [L]
      rw [PiTensorProduct.subsingletonEquiv_symm_apply, PiTensorProduct.subsingletonEquiv_symm_apply,
        PiTensorProduct.map_tprod]
      apply congrArg (PiTensorProduct.tprod ℂ)
      funext i
      fin_cases i
      simp
    · intro d h x v
      change L.symm (e 0 ((X 0).action x v)) = piTensorProductDifferential d x (L.symm (e 0 v))
      rw [h 0]
      dsimp only [L]
      rw [PiTensorProduct.subsingletonEquiv_symm_apply, PiTensorProduct.subsingletonEquiv_symm_apply,
        piTensorProductDifferential_tprod, Fin.sum_univ_one]
      apply congrArg (PiTensorProduct.tprod ℂ)
      funext i
      fin_cases i
      simp
  | succ r ih =>
    let Y := nonemptyPairTensor (fun i : Fin (r + 1) ↦ X i.succ)
    let D := ih (fun i : Fin (r + 1) ↦ X i.succ) (fun i ↦ V i.succ) (fun i ↦ e i.succ)
    have hX : nonemptyPairTensor X = (X 0).rationalTensorProduct Y := by
      unfold nonemptyPairTensor Y
      rw [List.ofFn_succ]
      rfl
    rw [hX]
    let E := (TensorProduct.congr (e 0) D.val).trans (piTensorHeadTail V).symm
    refine ⟨E, ?_, ?_⟩
    · intro p f h
      have he : E.toLinearMap.comp (atPoint p ((X 0).rationalTensorProduct Y).coaction) =
          (PiTensorProduct.map f).comp E.toLinearMap := by
        apply TensorProduct.ext'
        intro u v
        apply (piTensorHeadTail V).injective
        have hm := LinearMap.congr_fun (piTensorHeadTail_map V f) (E (u ⊗ₜ[ℂ] v))
        have ht := LinearMap.congr_fun
          (D.property.1 p (fun i ↦ f i.succ) (fun i ↦ h i.succ)) v
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hm ht ⊢
        rw [hm]
        have hpoint := LinearMap.congr_fun (pairTensor_atPoint p (X 0) Y) (u ⊗ₜ[ℂ] v)
        simp only [E, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
        refine (congrArg (TensorProduct.congr (e 0) D.val) hpoint).trans ?_
        simp only [TensorProduct.congr_tmul, TensorProduct.map_tmul]
        exact congrArg₂ (fun a b ↦ a ⊗ₜ[ℂ] b) (h 0 u) ht
      exact he
    · intro d h x v
      have he : E.toLinearMap.comp (((X 0).rationalTensorProduct Y).action x) =
          (piTensorProductDifferential d x).comp E.toLinearMap := by
        apply TensorProduct.ext'
        intro u w
        apply (piTensorHeadTail V).injective
        have hm := LinearMap.congr_fun (piTensorHeadTail_differential V d x) (E (u ⊗ₜ[ℂ] w))
        have ht := D.property.2 (fun i ↦ d i.succ) (fun i ↦ h i.succ) x w
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hm ⊢
        rw [hm]
        have hlie := Representations.rationalTensorProduct_action_tmul (X 0) Y x u w
        simp only [E, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, LinearMap.add_apply,
          TensorProduct.congr_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
        refine (congrArg (TensorProduct.congr (e 0) D.val) hlie).trans ?_
        simp only [map_add, TensorProduct.congr_tmul]
        exact congrArg₂ (· + ·)
          (congrArg (fun a ↦ a ⊗ₜ[ℂ] D.val w) (h 0 x u))
          (congrArg (fun b ↦ e 0 u ⊗ₜ[ℂ] b) ht)
      exact LinearMap.congr_fun he v

end ClassicalFPP
