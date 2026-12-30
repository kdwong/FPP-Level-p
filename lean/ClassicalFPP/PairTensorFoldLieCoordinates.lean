import ClassicalFPP.PairTensorFoldCoordinates
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoinducedPiProductLieAction

/-! The full Lie action in prescribed finite tensor coordinates. -/

noncomputable section
open Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

variable {g : Type} [LieRing g] [LieAlgebra ℂ g]

/-- Separating the first tensor factor separates its infinitesimal
operator from the sum of the remaining factor operators. -/
theorem piTensorHeadTail_differential {r : ℕ} (V : Fin (r + 1) → Type)
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (d : ∀ i, g →ₗ[ℂ] Module.End ℂ (V i)) (x : g) :
    (piTensorHeadTail V).toLinearMap.comp (piTensorProductDifferential d x) =
      (TensorProduct.map (d 0 x) LinearMap.id +
        TensorProduct.map LinearMap.id
          (piTensorProductDifferential (fun i : Fin r ↦ d i.succ) x)).comp
            (piTensorHeadTail V).toLinearMap := by
  classical
  apply LinearMap.ext_on_range (PiTensorProduct.span_tprod_eq_top (R := ℂ) (s := V))
  intro v
  have hzero : (fun j : Fin r ↦ Function.update v 0 (d 0 x (v 0)) j.succ) =
      (fun j : Fin r ↦ v j.succ) := by funext j; simp
  have hhead (i : Fin r) : Function.update v i.succ (d i.succ x (v i.succ)) 0 = v 0 :=
    Function.update_of_ne (Fin.succ_ne_zero i).symm _ _
  have htail (i : Fin r) :
      (fun j : Fin r ↦ Function.update v i.succ (d i.succ x (v i.succ)) j.succ) =
        Function.update (fun j : Fin r ↦ v j.succ) i (d i.succ x (v i.succ)) := by
    funext j
    by_cases h : j = i
    · subst j; simp
    · simp [Function.update_of_ne h, Function.update_of_ne (Fin.succ_injective r |>.ne h)]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
    piTensorProductDifferential_tprod, map_add, map_sum,
    piTensorHeadTail_tprod, Fin.sum_univ_succ, Function.update_self,
    hzero, hhead, htail, LinearMap.add_apply, TensorProduct.map_tmul,
    LinearMap.id_apply, TensorProduct.tmul_sum]

variable {B : Type} [CommRing B] [HopfAlgebra ℂ B] {P : GKCoordinates B g} [P.Presentation]

/-- Applying the prescribed line equivalences gives a finite tensor
equivalence intertwining both the compact and the Lie actions. -/
def pairTensorFoldEquivariantCoordinates {r : ℕ} (X : Fin r → Representations.{0} P)
    (V : Fin r → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (e : ∀ i, (X i).V ≃ₗ[ℂ] V i) :
    { E : ((List.ofFn X).foldr Representations.rationalTensorProduct
        (Representations.trivialCoefficients P (ModuleCat.of ℂ ℂ))).V ≃ₗ[ℂ] (⨂[ℂ] i, V i) //
      (∀ (p : B →ₐ[ℂ] ℂ) (f : ∀ i, Module.End ℂ (V i)),
        (∀ i v, e i (RationalComodule.atPoint p (X i).coaction v) = f i (e i v)) →
        E.toLinearMap.comp (RationalComodule.atPoint p
          ((List.ofFn X).foldr Representations.rationalTensorProduct
            (Representations.trivialCoefficients P (ModuleCat.of ℂ ℂ))).coaction) =
          (PiTensorProduct.map f).comp E.toLinearMap) ∧
      ∀ (d : ∀ i, g →ₗ[ℂ] Module.End ℂ (V i)),
        (∀ i x v, e i ((X i).action x v) = d i x (e i v)) →
        ∀ x v, E (((List.ofFn X).foldr Representations.rationalTensorProduct
          (Representations.trivialCoefficients P (ModuleCat.of ℂ ℂ))).action x v) =
            piTensorProductDifferential d x (E v) } := by
  induction r with
  | zero =>
    refine ⟨(PiTensorProduct.isEmptyEquiv (Fin 0)).symm, ?_, ?_⟩
    · intro p f h
      have hf : f = fun i ↦ LinearMap.id := funext (fun i ↦ Fin.elim0 i)
      rw [hf, PiTensorProduct.map_id, LinearMap.id_comp]
      apply LinearMap.ext
      intro z
      change (PiTensorProduct.isEmptyEquiv (R := ℂ) (Fin 0)).symm
        (RationalComodule.atPoint p
          (Representations.trivialCoefficients P (ModuleCat.of ℂ ℂ)).coaction z) = _
      rw [Representations.trivialCoefficients_atPoint]
      rfl
    · intro d h x v
      simp only [piTensorProductDifferential, Fin.sum_univ_zero, LinearMap.zero_apply]
      change (PiTensorProduct.isEmptyEquiv (R := ℂ) (s := V) (Fin 0)).symm (0 : ℂ) = 0
      exact map_zero _
  | succ r ih =>
    let Y := (List.ofFn (fun i : Fin r ↦ X i.succ)).foldr Representations.rationalTensorProduct
      (Representations.trivialCoefficients P (ModuleCat.of ℂ ℂ))
    let D := ih (fun i : Fin r ↦ X i.succ)
      (fun i : Fin r ↦ V i.succ) (fun i : Fin r ↦ e i.succ)
    rw [List.ofFn_succ]
    refine ⟨(TensorProduct.congr (e 0) D.val).trans (piTensorHeadTail V).symm, ?_, ?_⟩
    · intro p f h
      apply TensorProduct.ext'
      intro u v
      apply (piTensorHeadTail V).injective
      have hm := LinearMap.congr_fun (piTensorHeadTail_map V f)
        (((TensorProduct.congr (e 0) D.val).trans (piTensorHeadTail V).symm) (u ⊗ₜ[ℂ] v))
      have ht := LinearMap.congr_fun
        (D.property.1 p (fun i ↦ f i.succ) (fun i ↦ h i.succ)) v
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hm ht ⊢
      rw [hm]
      simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
        List.foldr_cons, pairTensor_atPoint, TensorProduct.congr_tmul,
        TensorProduct.map_tmul, h, ht]
      exact congrArg₂ (fun a b ↦ a ⊗ₜ[ℂ] b) (h 0 u) ht
    · intro d h x v
      let C := (TensorProduct.congr (e 0) D.val).trans (piTensorHeadTail V).symm
      have hC (w : (X 0).V ⊗[ℂ] Y.V) :
          piTensorHeadTail V (C w) = TensorProduct.congr (e 0) D.val w :=
        (piTensorHeadTail V).apply_symm_apply _
      have hi (w : Y.V) : D.val (Y.action x w) =
          piTensorProductDifferential (fun i : Fin r ↦ d i.succ) x (D.val w) :=
        D.property.2 (fun i ↦ d i.succ) (fun i ↦ h i.succ) x w
      change C ((Representations.rationalTensorProduct (X 0) Y).action x v) =
        piTensorProductDifferential d x (C v)
      induction v using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul u w =>
        apply (piTensorHeadTail V).injective
        rw [Representations.rationalTensorProduct_action_tmul, map_add, map_add, hC, hC]
        simp only [TensorProduct.congr_tmul]
        rw [h 0 x u, hi w]
        have he := LinearMap.congr_fun (piTensorHeadTail_differential V d x) (C (u ⊗ₜ[ℂ] w))
        simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, hC, LinearMap.add_apply,
          TensorProduct.congr_tmul, TensorProduct.map_tmul, LinearMap.id_apply] using he.symm

end ClassicalFPP
