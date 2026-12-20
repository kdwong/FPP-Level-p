import ClassicalFPP.FiniteIsotypicEvaluation
import Mathlib.RepresentationTheory.Semisimple
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Contraction

/-! Detection by a nonzero image in an embedded contragredient type. -/

noncomputable section

open Representation
open scoped MonoidAlgebra TensorProduct

namespace ClassicalFPP

/-- An equivariant linear map takes each full isotypic space into
the full isotypic space for the same compact representation. -/
theorem isotypic_map_mem_of_intertwiner
    {K F V W : Type*} [Group K] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ K F) (ρ : Representation ℂ K V) (σ : Representation ℂ K W)
    (L : ρ.IntertwiningMap σ) {x : V} (hx : x ∈ isotypic τ ρ) :
    L x ∈ isotypic τ σ := by
  obtain ⟨z, rfl⟩ := hx
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, Submodule.zero_mem]
  | add z w hz hw => exact (by rw [map_add, map_add]; exact Submodule.add_mem _ hz hw)
  | tmul f u => exact ⟨(L.comp f) ⊗ₜ[ℂ] u, rfl⟩

/-- Nonvanishing on a full isotypic space is preserved under pullback
by an equivalence of representations. -/
theorem exists_isotypic_evaluation_ne_zero_of_equiv
    {K F V W : Type*} [Group K] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ K F) (ρ : Representation ℂ K V) (σ : Representation ℂ K W)
    (e : ρ.Equiv σ) (φ : Module.Dual ℂ W)
    (h : ∃ x : isotypic τ σ, φ x.val ≠ 0) :
    ∃ x : isotypic τ ρ, φ (e x.val) ≠ 0 := by
  obtain ⟨x, hx⟩ := h
  have hy := isotypic_map_mem_of_intertwiner τ σ ρ e.symm.toIntertwiningMap x.property
  refine ⟨⟨e.symm x.val, hy⟩, ?_⟩
  change φ (e (e.symm x.val)) ≠ 0
  rw [Representation.Equiv.apply_symm_apply]
  exact hx

/-- Transposition of an intertwiner of contragredients detects a
functional on the full isotypic space. -/
theorem exists_isotypic_evaluation_ne_zero_of_dual_map
    {K F V : Type*} [Group K] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (τ : Representation ℂ K F) (ρ : Representation ℂ K V)
    (T : ρ.dual.IntertwiningMap τ.dual) (φ : Module.Dual ℂ V) (hT : T φ ≠ 0) :
    ∃ x : isotypic τ ρ, φ x ≠ 0 := by
  obtain ⟨u, hu⟩ : ∃ u : F, T φ u ≠ 0 := by
    by_contra! h
    exact hT (LinearMap.ext h)
  let S : F →ₗ[ℂ] V := (Module.evalEquiv ℂ V).symm.toLinearMap.comp
    (T.toLinearMap.dualMap.comp (Module.Dual.eval ℂ F))
  have hS (v : F) (χ : Module.Dual ℂ V) : χ (S v) = T χ v := by
    change χ ((Module.evalEquiv ℂ V).symm _) = _
    rw [Module.apply_evalEquiv_symm_apply]
    rfl
  let f : τ.IntertwiningMap ρ := S.intertwiningMap_of_isIntertwiningMap τ ρ (by
    intro k v
    apply (Module.evalEquiv ℂ V).injective
    apply LinearMap.ext
    intro χ
    change χ (S (τ k v)) = χ (ρ k (S v))
    calc
      χ (S (τ k v)) = T χ (τ k v) := hS _ _
      _ = (τ.dual k⁻¹ (T χ)) v := by simp [Module.Dual.transpose_apply]
      _ = T (ρ.dual k⁻¹ χ) v := congrArg (fun η : Module.Dual ℂ F ↦ η v)
        (T.isIntertwining _ _ (k⁻¹) χ).symm
      _ = (ρ.dual k⁻¹ χ) (S v) := (hS _ _).symm
      _ = χ (ρ k (S v)) := by simp [Module.Dual.transpose_apply])
  exact ⟨⟨f u, ⟨f ⊗ₜ[ℂ] u, rfl⟩⟩, (hS u φ).trans_ne hu⟩

/-- Let an equivariant map from the dual of a finite-dimensional
representation take a functional to a nonzero vector in an embedded
copy of the dual of `τ`. Then the functional is nonzero on the full
`τ`-isotypic space of the original representation. -/
theorem exists_isotypic_evaluation_ne_zero_of_dual_intertwiner
    {K F V W : Type*} [Group K] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ K F) (ρ : Representation ℂ K V) (σ : Representation ℂ K W)
    [IsSemisimpleRepresentation σ]
    (L : ρ.dual.IntertwiningMap σ) (i : τ.dual.IntertwiningMap σ)
    (hi : Function.Injective i) (φ : Module.Dual ℂ V)
    (hm : L φ ∈ i.range) (hn : L φ ≠ 0) :
    ∃ x : isotypic τ ρ, φ x ≠ 0 := by
  let : IsSemisimpleModule ℂ[K] σ.asModule :=
    (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule σ).mp inferInstance
  let j := IntertwiningMap.equivLinearMapAsModule _ _ i
  obtain ⟨q, hq⟩ := IsSemisimpleModule.extension_property j hi
    (LinearMap.id : τ.dual.asModule →ₗ[ℂ[K]] τ.dual.asModule)
  let p := (IntertwiningMap.equivLinearMapAsModule _ _).symm q
  obtain ⟨ψ, hψ⟩ := hm
  have hT : (p.comp L) φ = ψ := by
    change p (L φ) = ψ
    rw [← hψ]
    exact LinearMap.congr_fun hq ψ
  apply exists_isotypic_evaluation_ne_zero_of_dual_map τ ρ (p.comp L) φ
  rw [hT]
  intro hz
  apply hn
  rw [← hψ, hz, map_zero]

/-- An invariant pairing with a vector in the image of a compact
intertwiner detects the corresponding full isotypic space. -/
theorem exists_isotypic_evaluation_ne_zero_of_invariant_pairing
    {K F V Y Z : Type*} [Group K] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
    (τ : Representation ℂ K F) (ρ : Representation ℂ K V)
    (σ : Representation ℂ K Y) (γ : Representation ℂ K Z)
    (L : ρ.dual.IntertwiningMap σ) (i : τ.IntertwiningMap γ)
    (P : Y →ₗ[ℂ] Module.Dual ℂ Z)
    (hP : ∀ (p : K) y z, P (σ p y) (γ p z) = P y z)
    (φ : Module.Dual ℂ V) (u : F) (hu : P (L φ) (i u) ≠ 0) :
    ∃ x : isotypic τ ρ, φ x ≠ 0 := by
  let R : Y →ₗ[ℂ] Module.Dual ℂ F := i.toLinearMap.dualMap.comp P
  have hR : ∀ p y, R (σ p y) = τ.dual p (R y) := by
    intro p y
    apply LinearMap.ext
    intro v
    change P (σ p y) (i v) = P y (i (τ p⁻¹ v))
    have hi := i.isIntertwining _ _ p (τ p⁻¹ v)
    have ht : τ p (τ p⁻¹ v) = v :=
      (congrArg (fun m : Module.End ℂ F ↦ m v) (map_mul τ p p⁻¹)).symm.trans (by simp)
    rw [ht] at hi
    rw [hi, hP]
  let T := (R.intertwiningMap_of_isIntertwiningMap σ τ.dual hR).comp L
  apply exists_isotypic_evaluation_ne_zero_of_dual_map τ ρ T φ
  intro h
  exact hu (LinearMap.congr_fun h u)

/-- The product of two functionals intertwines the tensor of the two
contragredients with the contragredient of the tensor product. -/
theorem dualDistribEquiv_tprod_intertwines
    {K V W : Type*} [Group K] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ K V) (σ : Representation ℂ K W) (p : K)
    (z : Module.Dual ℂ V ⊗[ℂ] Module.Dual ℂ W) :
    TensorProduct.dualDistribEquiv ℂ V W ((ρ.dual.tprod σ.dual) p z) =
      (ρ.tprod σ).dual p (TensorProduct.dualDistribEquiv ℂ V W z) := by
  let E := TensorProduct.dualDistribEquiv ℂ V W
  have h : E.toLinearMap.comp ((ρ.dual.tprod σ.dual) p) =
      ((ρ.tprod σ).dual p).comp E.toLinearMap := by
    apply TensorProduct.ext'
    intro f g
    apply TensorProduct.ext'
    intro v w
    change E ((ρ.dual.tprod σ.dual) p (f ⊗ₜ[ℂ] g)) (v ⊗ₜ[ℂ] w) =
      (ρ.tprod σ).dual p (E (f ⊗ₜ[ℂ] g)) (v ⊗ₜ[ℂ] w)
    simp only [Representation.tprod_apply, TensorProduct.map_tmul, Representation.dual_apply,
      Module.Dual.transpose_apply]
    change TensorProduct.dualDistrib ℂ V W _ (v ⊗ₜ[ℂ] w) =
      TensorProduct.dualDistrib ℂ V W (f ⊗ₜ[ℂ] g) ((ρ p⁻¹ v) ⊗ₜ[ℂ] (σ p⁻¹ w))
    simp only [TensorProduct.dualDistrib_apply, LinearMap.comp_apply]
  exact LinearMap.congr_fun h z

end ClassicalFPP
