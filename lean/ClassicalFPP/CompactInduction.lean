import SharedGK.Modules.Basic
import ClassicalFPP.RationalComoduleExact
import TauCeti.Algebra.Coalgebra.Comodule.Corestrict

noncomputable section

open scoped TensorProduct
open TauCeti

namespace ClassicalFPP.CompactInduction

variable {A B U V W : Type*} [CommRing A] [Bialgebra ℂ A] [CommRing B] [Bialgebra ℂ B]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

local notation "Hom" => Comodule.Hom ℂ
local notation "α" => TensorProduct.assoc ℂ

/-- The cofree right comodule on the coefficient space (V). -/
@[implicit_reducible] def cofree (A V : Type*) [CommRing A] [Bialgebra ℂ A]
    [AddCommGroup V] [Module ℂ V] : Comodule ℂ A (V ⊗[ℂ] A) := by
  let D := (α V A A).symm.toLinearMap.comp (Coalgebra.comul.lTensor V)
  have h (v : V) (a : A) : D (v ⊗ₜ[ℂ] a) = (TensorProduct.mk ℂ V A v).rTensor A (Coalgebra.comul a) := by
    change (α V A A).symm (v ⊗ₜ[ℂ] Coalgebra.comul a) = _
    induction (Coalgebra.comul (R := ℂ) a) using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp
    | add x y hx hy => simp [TensorProduct.tmul_add, hx, hy]
  refine ⟨D, ?_, ?_⟩
  · refine TensorProduct.ext' fun v a ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, h]
    let j := TensorProduct.mk ℂ V A v
    have hD : D.comp j = j.rTensor A ∘ₗ Coalgebra.comul := LinearMap.ext (h v)
    rw [← LinearMap.comp_apply (D.rTensor A), ← LinearMap.rTensor_comp, hD,
      LinearMap.rTensor_comp, LinearMap.comp_apply]
    have hn : (α (V ⊗[ℂ] A) A A).toLinearMap.comp ((j.rTensor A).rTensor A) =
        (j.rTensor (A ⊗[ℂ] A)).comp (α A A A).toLinearMap := by
      ext x y z
      simp
    have hna := LinearMap.congr_fun hn ((Coalgebra.comul (R := ℂ)).rTensor A (Coalgebra.comul a))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Coalgebra.coassoc_apply] at hna
    rw [hna]
    have hf : (j.rTensor (A ⊗[ℂ] A)).comp (Coalgebra.comul.lTensor A) =
        (Coalgebra.comul.lTensor (V ⊗[ℂ] A)).comp (j.rTensor A) := by
      ext x y
      simp
    exact LinearMap.congr_fun hf (Coalgebra.comul a)
  · refine TensorProduct.ext' fun v a ↦ ?_
    simp only [LinearMap.comp_apply, h]
    let j := TensorProduct.mk ℂ V A v
    have hf : (Coalgebra.counit.lTensor (V ⊗[ℂ] A)).comp (j.rTensor A) =
        (j.rTensor ℂ).comp (Coalgebra.counit.lTensor A) := by
      ext x y
      simp
    rw [← LinearMap.comp_apply (Coalgebra.counit.lTensor (V ⊗[ℂ] A)), hf,
      LinearMap.comp_apply, Coalgebra.lTensor_counit_comul, LinearMap.rTensor_tmul]
    rfl

local instance : Comodule ℂ A (V ⊗[ℂ] A) := cofree A V

private theorem cofree_coact :
    Comodule.coact (R := ℂ) (C := A) (M := V ⊗[ℂ] A) = (α V A A).symm.toLinearMap ∘ₗ Coalgebra.comul.lTensor V := rfl

/-- Evaluation at the identity of an algebraic group is contraction with the counit. -/
def evaluation : V ⊗[ℂ] A →ₗ[ℂ] V := LinearMap.tensorComponent Coalgebra.counit

private theorem cofree_evaluation_coact (x : V ⊗[ℂ] A) :
    (evaluation : V ⊗[ℂ] A →ₗ[ℂ] V).rTensor A (Comodule.coact (R := ℂ) (C := A) x) = x := by
  suffices h : (evaluation : V ⊗[ℂ] A →ₗ[ℂ] V).rTensor A ∘ₗ Comodule.coact (R := ℂ) (C := A) =
      LinearMap.id from LinearMap.congr_fun h x
  refine TensorProduct.ext' fun v a ↦ ?_
  simp only [LinearMap.comp_apply, cofree_coact, LinearMap.lTensor_tmul, LinearEquiv.coe_coe]
  have h : (evaluation : V ⊗[ℂ] A →ₗ[ℂ] V).rTensor A ∘ₗ
      (α V A A).symm.toLinearMap ∘ₗ TensorProduct.mk ℂ V (A ⊗[ℂ] A) v =
      (TensorProduct.mk ℂ V A v).comp
        ((TensorProduct.lid ℂ A).toLinearMap.comp (Coalgebra.counit.rTensor A)) := by
    refine TensorProduct.ext' fun a b ↦ ?_
    simp [evaluation, TensorProduct.smul_tmul']
  have h' := LinearMap.congr_fun h (Coalgebra.comul a)
  simpa using h'

variable [Comodule ℂ A U]

/-- A linear map to the coefficients extends to a unique map into the cofree comodule. -/
def cofreeLift (f : U →ₗ[ℂ] V) : Hom A U (V ⊗[ℂ] A) :=
  ⟨f.rTensor A ∘ₗ Comodule.coact (R := ℂ) (C := A), by
    apply LinearMap.ext
    intro u
    rw [← (α V A A).injective.eq_iff]
    simp only [LinearMap.comp_apply, cofree_coact, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]
    have hn : (α V A A).toLinearMap.comp (TensorProduct.map (f.rTensor A ∘ₗ Comodule.coact (R := ℂ) (C := A)) (LinearMap.id : A →ₗ[ℂ] A)) =
        (f.rTensor (A ⊗[ℂ] A)).comp ((α U A A).toLinearMap.comp
          ((Comodule.coact (R := ℂ) (C := A) (M := U)).rTensor A)) := by
      refine TensorProduct.ext' fun u' a ↦ ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
        LinearMap.id_apply, LinearMap.rTensor_def]
      simpa using (TensorProduct.map_map_assoc f (LinearMap.id : A →ₗ[ℂ] A)
        (LinearMap.id : A →ₗ[ℂ] A) (Comodule.coact (R := ℂ) (C := A) u' ⊗ₜ[ℂ] a)).symm
    have hf : (f.rTensor (A ⊗[ℂ] A)).comp (Coalgebra.comul.lTensor U) =
        (Coalgebra.comul.lTensor V).comp (f.rTensor A) := by
      ext u' a
      simp
    have h := LinearMap.congr_fun hn (Comodule.coact (R := ℂ) (C := A) u)
    have h' := LinearMap.congr_fun hf (Comodule.coact (R := ℂ) (C := A) u)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Comodule.coassoc_apply] at h h'
    exact h.trans h'⟩

@[simp] theorem evaluation_cofreeLift (f : U →ₗ[ℂ] V) (u : U) :
    evaluation (cofreeLift (A := A) f u) = f u := by
  change LinearMap.tensorComponent Coalgebra.counit (TensorProduct.map f LinearMap.id (Comodule.coact (R := ℂ) (C := A) u)) = _
  rw [LinearMap.tensorComponent_map]
  have h : LinearMap.tensorComponent Coalgebra.counit (Comodule.coact (R := ℂ) (C := A) u) = u := by
    simp [LinearMap.tensorComponent]
  simp [h]

theorem cofree_hom_ext {f g : Hom A U (V ⊗[ℂ] A)}
    (h : ∀ u, evaluation (f u) = evaluation (g u)) : f = g := by
  have hl (j : Hom A U (V ⊗[ℂ] A)) (u : U) :
      j u = ((evaluation.comp j.toLinearMap).rTensor A) (Comodule.coact (R := ℂ) (C := A) u) := by
    rw [LinearMap.rTensor_comp, LinearMap.comp_apply, LinearMap.rTensor_def _ j.toLinearMap,
      j.map_coact_apply, cofree_evaluation_coact]
  have he : (evaluation : V ⊗[ℂ] A →ₗ[ℂ] V).comp f.toLinearMap =
      evaluation.comp g.toLinearMap := LinearMap.ext h
  exact Comodule.Hom.ext fun u ↦ by rw [hl f u, hl g u, he]

section Corestriction

variable [Comodule ℂ B V]

private def cotensorCondition (r : A →ₗc[ℂ] B) : Hom A (V ⊗[ℂ] A) ((V ⊗[ℂ] B) ⊗[ℂ] A) := by
  let L : Hom A (V ⊗[ℂ] A) ((V ⊗[ℂ] B) ⊗[ℂ] A) :=
    cofreeLift (Comodule.coact (R := ℂ) (C := B) ∘ₗ evaluation)
  let R : Hom A (V ⊗[ℂ] A) ((V ⊗[ℂ] B) ⊗[ℂ] A) :=
    cofreeLift ((evaluation : V ⊗[ℂ] A →ₗ[ℂ] V).rTensor B ∘ₗ Comodule.corestrictCoact r)
  refine ⟨L.toLinearMap - R.toLinearMap, ?_⟩
  have h (x : (V ⊗[ℂ] A) ⊗[ℂ] A) :
      TensorProduct.map (L.toLinearMap - R.toLinearMap) (LinearMap.id : A →ₗ[ℂ] A) x =
        TensorProduct.map L.toLinearMap (LinearMap.id : A →ₗ[ℂ] A) x -
          TensorProduct.map R.toLinearMap (LinearMap.id : A →ₗ[ℂ] A) x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul v a => simp [TensorProduct.sub_tmul]
    | add x y hx hy => simp only [map_add, hx, hy]; abel
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, h, L.map_coact_apply, R.map_coact_apply,
    LinearMap.sub_apply, map_sub, Comodule.Hom.coe_toLinearMap]

/-- The algebraic compact picture is the cotensor product of the inducing
comodule with the coordinate coalgebra of the ambient compact group. -/
def cotensor (r : A →ₗc[ℂ] B) : Subcomodule ℂ A (V ⊗[ℂ] A) :=
  RationalComodule.kernel (cotensorCondition r)

private theorem cotensorCondition_comp_eq_zero (r : A →ₗc[ℂ] B) (f : Hom A U (V ⊗[ℂ] A)) :
    (cotensorCondition r).comp f = 0 ↔
      ((evaluation : V ⊗[ℂ] A →ₗ[ℂ] V).comp f.toLinearMap).rTensor B ∘ₗ
        Comodule.corestrictCoact r =
      Comodule.coact (R := ℂ) (C := B) ∘ₗ (evaluation.comp f.toLinearMap) := by
  let g := (cotensorCondition r).comp f
  have hg : g = 0 ↔ ∀ u, evaluation (g u) = 0 := by
    constructor
    · intro h u
      simp [h]
    · intro h
      apply cofree_hom_ext
      simpa using h
  rw [hg]
  let _ : Comodule ℂ B U := Comodule.Corestrict r
  let _ : Comodule ℂ B (V ⊗[ℂ] A) := Comodule.Corestrict r
  have hn (u : U) : (Comodule.corestrictCoact r) (f u) =
      f.toLinearMap.rTensor B (Comodule.corestrictCoact r u) :=
    ((Comodule.corestrictHom r f).map_coact_apply u).symm
  have he (u : U) : evaluation (g u) =
      Comodule.coact (R := ℂ) (C := B) (evaluation (f u)) -
        (evaluation : V ⊗[ℂ] A →ₗ[ℂ] V).rTensor B (Comodule.corestrictCoact r (f u)) := by
    change evaluation
      (cofreeLift (A := A) (Comodule.coact (R := ℂ) (C := B) ∘ₗ evaluation) (f u) -
       cofreeLift (A := A) ((evaluation : V ⊗[ℂ] A →ₗ[ℂ] V).rTensor B ∘ₗ
         Comodule.corestrictCoact r) (f u)) = _
    rw [map_sub, evaluation_cofreeLift, evaluation_cofreeLift]
    rfl
  simp only [he, hn, ← LinearMap.rTensor_comp_apply, sub_eq_zero]
  exact ⟨fun h ↦ LinearMap.ext fun u ↦ (h u).symm,
    fun h u ↦ (LinearMap.congr_fun h u).symm⟩

/-- Algebraic Frobenius reciprocity for the compact picture. The forward
map is evaluation at the identity and its inverse takes the rational
matrix coefficients of the inducing map. -/
def frobeniusReciprocity (r : A →ₗc[ℂ] B) :
    letI := Comodule.Corestrict (M := U) r
    Hom A U (cotensor (V := V) r) ≃ₗ[ℂ] Hom B U V := by
  letI := Comodule.Corestrict (M := U) r
  let i := (cotensor (V := V) r).subtype
  let c := cotensorCondition (V := V) r
  let forward (f : Hom A U (cotensor (V := V) r)) : Hom B U V :=
    ⟨evaluation.comp (i.comp f).toLinearMap, by
      apply (cotensorCondition_comp_eq_zero r (i.comp f)).mp
      exact Comodule.Hom.ext fun u ↦ (f u).property⟩
  let inverse (f : Hom B U V) : Hom A U (cotensor (V := V) r) := by
    let L := cofreeLift (A := A) f.toLinearMap
    have he : (evaluation : V ⊗[ℂ] A →ₗ[ℂ] V).comp L.toLinearMap =
        f.toLinearMap := LinearMap.ext (evaluation_cofreeLift f.toLinearMap)
    have h := (cotensorCondition_comp_eq_zero r L).mpr (by
      rw [he]
      exact f.map_coact)
    apply L.codRestrict (cotensor r)
    intro u
    change c (L u) = 0
    exact DFunLike.congr_fun h u
  refine
    { toFun := forward
      invFun := inverse
      left_inv := ?_
      right_inv := ?_
      map_add' := ?_
      map_smul' := ?_ }
  · intro f g
    apply Comodule.Hom.ext
    intro u
    change evaluation ((i.comp f) u + (i.comp g) u) = _
    exact map_add _ _ _
  · intro s f
    apply Comodule.Hom.ext
    intro u
    change evaluation (s • (i.comp f) u) = _
    exact map_smul _ _ _
  · intro f
    have h : cofreeLift (A := A) (evaluation.comp (i.comp f).toLinearMap) = i.comp f := by
      apply cofree_hom_ext
      intro u
      simp
    apply Comodule.Hom.ext
    intro u
    apply Subtype.ext
    exact DFunLike.congr_fun h u
  · intro f
    apply Comodule.Hom.ext
    exact evaluation_cofreeLift f.toLinearMap

end Corestriction

end ClassicalFPP.CompactInduction
