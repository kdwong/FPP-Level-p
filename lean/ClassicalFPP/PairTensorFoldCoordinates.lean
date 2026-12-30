import ClassicalFPP.PairTensorFactorAction
import ClassicalFPP.PairTrivialCoefficients
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-! Prescribed coordinates on a finite tensor product of algebraic joint modules. -/

noncomputable section
open scoped TensorProduct
open ClassicalFPP.RationalComodule

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

private abbrev tensorHeadTailIndices (r : ℕ) : Fin 1 ⊕ Fin r ≃ Fin (r + 1) where
  toFun := Sum.elim (fun _ ↦ 0) Fin.succ
  invFun := Fin.cases (.inl 0) Sum.inr
  left_inv := by
    rintro (i | i)
    · have h : i = 0 := Subsingleton.elim _ _; subst i; rfl
    · rfl
  right_inv := Fin.cases rfl (fun _ ↦ rfl)

/-- Separating the first factor of a finite tensor product. -/
def piTensorHeadTail {r : ℕ} (V : Fin (r + 1) → Type)
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] :
    (⨂[ℂ] i, V i) ≃ₗ[ℂ] V 0 ⊗[ℂ] (⨂[ℂ] i : Fin r, V i.succ) :=
  ((PiTensorProduct.reindex ℂ V (tensorHeadTailIndices r).symm).trans
    (PiTensorProduct.tmulEquivDep ℂ (fun i ↦ V (tensorHeadTailIndices r i))).symm).trans
      (TensorProduct.congr (PiTensorProduct.subsingletonEquiv (0 : Fin 1))
        (LinearEquiv.refl ℂ _))

@[simp] theorem piTensorHeadTail_tprod {r : ℕ} (V : Fin (r + 1) → Type)
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] (v : ∀ i, V i) :
    piTensorHeadTail V (PiTensorProduct.tprod ℂ v) =
      v 0 ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ (fun i : Fin r ↦ v i.succ) := by
  let C := TensorProduct.congr
    (PiTensorProduct.subsingletonEquiv (R := ℂ) (s := fun _ : Fin 1 ↦ V 0) (0 : Fin 1))
    (LinearEquiv.refl ℂ (⨂[ℂ] i : Fin r, V i.succ))
  have hsplit := PiTensorProduct.tmulEquivDep_symm_apply ℂ
    (fun i : Fin 1 ⊕ Fin r ↦ V (tensorHeadTailIndices r i))
    (fun i ↦ v (tensorHeadTailIndices r i))
  have hr := PiTensorProduct.reindex_tprod (R := ℂ) (s := V) (tensorHeadTailIndices r).symm v
  exact (congrArg (fun z ↦ C
    ((PiTensorProduct.tmulEquivDep ℂ (fun i ↦ V (tensorHeadTailIndices r i))).symm z)) hr).trans
    ((congrArg C hsplit).trans
      ((TensorProduct.congr_tmul _ _ _ _).trans
        (congrArg (fun z ↦ z ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ (fun i : Fin r ↦ v i.succ))
          (PiTensorProduct.subsingletonEquiv_apply_tprod (R := ℂ) (0 : Fin 1) (fun _ ↦ v 0)))))

theorem piTensorHeadTail_map {r : ℕ} (V : Fin (r + 1) → Type)
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] (f : ∀ i, Module.End ℂ (V i)) :
    (piTensorHeadTail V).toLinearMap.comp (PiTensorProduct.map f) =
      (TensorProduct.map (f 0) (PiTensorProduct.map (fun i : Fin r ↦ f i.succ))).comp
        (piTensorHeadTail V).toLinearMap := by
  apply LinearMap.ext_on_range (PiTensorProduct.span_tprod_eq_top (R := ℂ) (s := V))
  intro v
  simp only [LinearMap.comp_apply, PiTensorProduct.map_tprod, LinearEquiv.coe_coe,
    piTensorHeadTail_tprod, TensorProduct.map_tmul]

variable {B g : Type} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates B g} [P.Presentation]

private def tensorFoldCoordinatesData {r : ℕ} (X : Fin r → Representations.{0} P)
    (V : Fin r → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (e : ∀ i, (X i).V ≃ₗ[ℂ] V i) :
    { E : ((List.ofFn X).foldr Representations.rationalTensorProduct
        (Representations.trivialCoefficients P (ModuleCat.of ℂ ℂ))).V ≃ₗ[ℂ] (⨂[ℂ] i, V i) //
      ∀ (p : B →ₐ[ℂ] ℂ) (f : ∀ i, Module.End ℂ (V i)),
        (∀ i v, e i (atPoint p (X i).coaction v) = f i (e i v)) →
        E.toLinearMap.comp
          (atPoint p ((List.ofFn X).foldr Representations.rationalTensorProduct
            (Representations.trivialCoefficients P (ModuleCat.of ℂ ℂ))).coaction) =
          (PiTensorProduct.map f).comp E.toLinearMap } := by
  induction r with
  | zero =>
    refine ⟨(PiTensorProduct.isEmptyEquiv (Fin 0)).symm, ?_⟩
    intro p f h
    have hf : f = fun i ↦ LinearMap.id := funext (fun i ↦ Fin.elim0 i)
    rw [hf, PiTensorProduct.map_id, LinearMap.id_comp]
    apply LinearMap.ext
    intro z
    change (PiTensorProduct.isEmptyEquiv (R := ℂ) (Fin 0)).symm
      (atPoint p (Representations.trivialCoefficients P (ModuleCat.of ℂ ℂ)).coaction z) = _
    rw [Representations.trivialCoefficients_atPoint]
    rfl
  | succ r ih =>
    letI : ∀ i : Fin r, AddCommGroup (V i.succ) := fun i ↦ inferInstance
    letI : ∀ i : Fin r, Module ℂ (V i.succ) := fun i ↦ inferInstance
    let D := ih (fun i ↦ X i.succ) (fun i ↦ V i.succ) (fun i ↦ e i.succ)
    rw [List.ofFn_succ]
    refine ⟨(TensorProduct.congr (e 0) D.val).trans (piTensorHeadTail V).symm, ?_⟩
    intro p f h
    apply TensorProduct.ext'
    intro u v
    apply (piTensorHeadTail V).injective
    have hm := LinearMap.congr_fun (piTensorHeadTail_map V f)
      (((TensorProduct.congr (e 0) D.val).trans (piTensorHeadTail V).symm) (u ⊗ₜ[ℂ] v))
    have ht := LinearMap.congr_fun (D.property p (fun i ↦ f i.succ) (fun i ↦ h i.succ)) v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hm ht ⊢
    rw [hm]
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
      List.foldr_cons, pairTensor_atPoint, TensorProduct.congr_tmul,
      TensorProduct.map_tmul, h, ht]
    exact congrArg₂ (fun a b ↦ a ⊗ₜ[ℂ] b) (h 0 u) ht

/-- Applying each prescribed equivalence identifies the ordered finite
 tensor coefficient with the corresponding indexed tensor product. -/
def pairTensorFoldCoordinates {r : ℕ} (X : Fin r → Representations.{0} P)
    (V : Fin r → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (e : ∀ i, (X i).V ≃ₗ[ℂ] V i) :
    ((List.ofFn X).foldr Representations.rationalTensorProduct
      (Representations.trivialCoefficients P (ModuleCat.of ℂ ℂ))).V ≃ₗ[ℂ] (⨂[ℂ] i, V i) :=
  (tensorFoldCoordinatesData X V e).val

/-- Factorwise point identities imply the full finite tensor identity
in the prescribed coordinates. -/
theorem pairTensorFoldCoordinates_atPoint {r : ℕ} (X : Fin r → Representations.{0} P)
    (V : Fin r → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (e : ∀ i, (X i).V ≃ₗ[ℂ] V i) (p : B →ₐ[ℂ] ℂ)
    (f : ∀ i, Module.End ℂ (V i))
    (h : ∀ i v, e i (atPoint p (X i).coaction v) = f i (e i v)) :
    (pairTensorFoldCoordinates X V e).toLinearMap.comp
      (atPoint p ((List.ofFn X).foldr Representations.rationalTensorProduct
        (Representations.trivialCoefficients P (ModuleCat.of ℂ ℂ))).coaction) =
      (PiTensorProduct.map f).comp (pairTensorFoldCoordinates X V e).toLinearMap :=
  (tensorFoldCoordinatesData X V e).property p f h

end ClassicalFPP
