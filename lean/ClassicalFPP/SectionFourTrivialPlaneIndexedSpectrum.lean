import ClassicalFPP.SectionFourTrivialPlaneSpectatorEvaluation
import ClassicalFPP.SectionFourPlaneDiscreteRationalCompactPoints
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

noncomputable section

open Module LieAlgebra LieModule
open ClassicalFPP.RationalComodule
open scoped TensorProduct BigOperators

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour.RealPlane

universe u

private theorem sigmaBasis_cast {V : Type*} [AddCommGroup V] [Module ℂ V]
    {A B : Σ κ : Type u, Basis κ ℂ V} (h : A = B) (i : A.1) :
    A.2 i = B.2 (Equiv.cast (congrArg Sigma.fst h) i) := by
  cases h
  rfl

/-- The circle spectrum on a finite tensor of algebraic inducing factors
is the circle spectrum of its active discrete-series plane when every
other factor has zero action of the active circle. -/
theorem planeFibreSmallWeights_of_indexedTensor
    {ι D : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup D] [Module ℂ D]
    [LieRingModule planeLie D] [LieModule ℂ planeLie D]
    (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
    (k : ℕ) (i₀ : ι)
    (F : D ≃ₗ[ℂ] (⨂[ℂ] i, M i)) (E : M i₀ ≃ₗ[ℂ] planeDiscreteCarrier)
    (hF : ∀ a : ∀ i, M i,
      F (⁅planeH, F.symm (PiTensorProduct.tprod ℂ a)⁆) =
        PiTensorProduct.tprod ℂ
          (Function.update a i₀ (E.symm (planeDiscreteH k (E (a i₀)))))) :
    PlaneFibreSmallWeights (D := D) k := by
  classical
  let bD : Basis (Bool × ℕ) ℂ (M i₀) :=
    (Finsupp.basisSingleOne : Basis (Bool × ℕ) ℂ planeDiscreteCarrier).map E.symm
  let bU := bD.reindex (Equiv.ulift.symm : (Bool × ℕ) ≃ ULift.{u} (Bool × ℕ))
  let bi (i : ι) : Σ κ : Type u, Basis κ ℂ (M i) := by
    by_cases h : i = i₀
    · subst i
      exact ⟨ULift.{u} (Bool × ℕ), bU⟩
    · exact ⟨_, Module.Free.chooseBasis ℂ (M i)⟩
  have hb₀ : bi i₀ = ⟨ULift.{u} (Bool × ℕ), bU⟩ := by simp [bi]
  let ξ (i : ι) := (bi i).1
  let b := Basis.piTensorProduct (fun i ↦ (bi i).2)
  let u : ξ i₀ ≃ Bool × ℕ := (Equiv.cast (congrArg Sigma.fst hb₀)).trans Equiv.ulift
  have hb (j : ξ i₀) : (bi i₀).2 j = bD (u j) := by
    simpa only [bU, Basis.reindex_apply, Equiv.symm_symm, Equiv.trans_apply, u] using
      sigmaBasis_cast hb₀ j
  let β (a : ∀ i, ξ i) := planeDiscreteWeight k (u (a i₀)).1 (u (a i₀)).2
  let T := (F.conjAlgEquiv ℂ) (LieModule.toEnd ℂ planeLie D planeH)
  have hB (a : ∀ i, ξ i) : T (b a) = β a • b a := by
    rw [Basis.piTensorProduct_apply]
    change F (⁅planeH, F.symm (PiTensorProduct.tprod ℂ (fun i ↦ (bi i).2 (a i)))⁆) = _
    rw [hF]
    have he : E.symm (planeDiscreteH k (E ((bi i₀).2 (a i₀)))) = β a • (bi i₀).2 (a i₀) := by
      rw [hb (a i₀)]
      change E.symm (planeDiscreteH k (E (E.symm (planeDiscreteBasis (u (a i₀)).1 (u (a i₀)).2)))) =
        β a • E.symm (planeDiscreteBasis (u (a i₀)).1 (u (a i₀)).2)
      rw [LinearEquiv.apply_symm_apply, planeDiscreteH_basis, map_smul]
    rw [he]
    rw [(PiTensorProduct.tprod ℂ).map_update_smul, Function.update_eq_self]
  intro q hlo hhi hplus hminus v hv
  by_contra hn
  have hFv : F v ≠ 0 := fun hz ↦ hn (F.injective (hz.trans (map_zero F).symm))
  have hEig : T (F v) = (q : ℂ) • F v := by
    change F (⁅planeH, F.symm (F v)⁆) = _
    change ⁅planeH, v⁆ = (q : ℂ) • v at hv
    rw [LinearEquiv.symm_apply_apply, hv, map_smul]
  obtain ⟨a, ha⟩ := spanning_eigenvalue_mem T b β hB b.span_eq (q : ℂ) (F v) hFv hEig
  obtain ⟨⟨s,r⟩, hs⟩ := (Equiv.refl (Bool × ℕ)).surjective (u (a i₀))
  have hq : planeDiscreteWeight k s r = (q : ℂ) := by
    change (q : ℂ) = planeDiscreteWeight k (u (a i₀)).1 (u (a i₀)).2 at ha
    simpa only [← hs, Equiv.refl_apply] using ha.symm
  have hr : r = 0 := by
    by_contra hr
    have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
    have he := congrArg Complex.re hq
    cases s <;> norm_num [planeDiscreteWeight] at he <;> linarith
  subst r
  cases s
  · apply hminus
    simpa [planeDiscreteWeight] using (congrArg Complex.re hq).symm
  · apply hplus
    simpa [planeDiscreteWeight] using (congrArg Complex.re hq).symm

/-- Comparison of diagonal eigenvalues on the full inducing tensor,
with no restriction on the multiplicity of an eigenspace. -/
theorem planeFibre_point_of_indexedTensor_eigen
    {ι D : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup D] [Module ℂ D]
    [LieRingModule planeLie D] [LieModule ℂ planeLie D]
    (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
    (k : ℕ) (hk : 0 < k) (i₀ : ι) (z : ℂˣ)
    (F : D ≃ₗ[ℂ] (⨂[ℂ] i, M i)) (E : M i₀ ≃ₗ[ℂ] planeDiscreteCarrier)
    (hF : ∀ a : ∀ i, M i,
      F (⁅planeH, F.symm (PiTensorProduct.tprod ℂ a)⁆) =
        PiTensorProduct.tprod ℂ
          (Function.update a i₀ (E.symm (planeDiscreteH k (E (a i₀))))))
    (G : D →ₗ[ℂ] D)
    (hG : ∀ a : ∀ i, M i,
      F (G (F.symm (PiTensorProduct.tprod ℂ a))) =
        PiTensorProduct.tprod ℂ (Function.update a i₀ (E.symm
          (atPoint (planeOrthogonalDiagonalPoint z) (planeDiscreteRationalCompact k hk) (E (a i₀)))))) :
    ∀ (j : ℤ) (u : D), ⁅planeH,u⁆ = (j : ℂ) • u →
      G u = ((z ^ j : ℂˣ) : ℂ) • u := by
  classical
  let B : Basis (Bool × ℕ) ℂ (M i₀) :=
    (Finsupp.basisSingleOne : Basis (Bool × ℕ) ℂ planeDiscreteCarrier).map E.symm
  let bU := B.reindex (Equiv.ulift.symm : (Bool × ℕ) ≃ ULift.{u} (Bool × ℕ))
  let bi (i : ι) : Σ κ : Type u, Basis κ ℂ (M i) := by
    by_cases h : i = i₀
    · subst i
      exact ⟨ULift.{u} (Bool × ℕ), bU⟩
    · exact ⟨_,Module.Free.chooseBasis ℂ (M i)⟩
  have hb₀ : bi i₀ = ⟨ULift.{u} (Bool × ℕ), bU⟩ := by simp [bi]
  let ub : (bi i₀).1 ≃ Bool × ℕ := (Equiv.cast (congrArg Sigma.fst hb₀)).trans Equiv.ulift
  have hb (a : (bi i₀).1) : (bi i₀).2 a = B (ub a) := by
    simpa only [bU, Basis.reindex_apply, Equiv.symm_symm, Equiv.trans_apply, ub] using
      sigmaBasis_cast hb₀ a
  let b := (Basis.piTensorProduct (fun i ↦ (bi i).2)).map F.symm
  let weight (a : ∀ i, (bi i).1) : ℤ :=
    if (ub (a i₀)).1 then (k : ℤ) + 2 * (ub (a i₀)).2 else -((k : ℤ) + 2 * (ub (a i₀)).2)
  have hactive (a : ∀ i, (bi i).1) :
      E.symm (planeDiscreteBasis (ub (a i₀)).1 (ub (a i₀)).2) = (bi i₀).2 (a i₀) :=
    (hb (a i₀)).symm
  have hA (a : ∀ i, (bi i).1) : ⁅planeH,b a⁆ = (weight a : ℂ) • b a := by
    apply F.injective
    rw [Basis.map_apply,Basis.piTensorProduct_apply,hF,map_smul,LinearEquiv.apply_symm_apply,hb]
    rw [show E (B (ub (a i₀))) = planeDiscreteBasis (ub (a i₀)).1 (ub (a i₀)).2 by
      simp [B,planeDiscreteBasis],planeDiscreteH_basis,map_smul]
    simp only [B,Basis.map_apply,weight,planeDiscreteWeight,Int.cast_ite,Int.cast_neg,
      Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat]
    rw [(PiTensorProduct.tprod ℂ).map_update_smul, hactive a, Function.update_eq_self]
  have hC (a : ∀ i, (bi i).1) : G (b a) = ((z ^ weight a : ℂˣ) : ℂ) • b a := by
    apply F.injective
    rw [Basis.map_apply,Basis.piTensorProduct_apply,hG,map_smul,LinearEquiv.apply_symm_apply,hb]
    rw [show E (B (ub (a i₀))) = planeDiscreteBasis (ub (a i₀)).1 (ub (a i₀)).2 by
      simp [B,planeDiscreteBasis],planeDiscreteRationalCompact_diagonal_basis,map_smul]
    rw [(PiTensorProduct.tprod ℂ).map_update_smul, hactive a, Function.update_eq_self]
    have hcast : ((k + 2 * (ub (a i₀)).2 : ℕ) : ℤ) = (k : ℤ) + 2 * (ub (a i₀)).2 := by
      push_cast <;> rfl
    cases h : (ub (a i₀)).1 <;>
      simp only [weight, h, Bool.false_eq_true, if_false, if_true, Units.val_zpow_eq_zpow_val,
        Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, ← hcast, zpow_neg, zpow_natCast, inv_pow]
  intro j u hu
  have hzero (a : ∀ i, (bi i).1) (ha : weight a ≠ j) : b.repr u a = 0 := by
    have hrow : (b.coord a).comp (LieModule.toEnd ℂ planeLie D planeH) =
        (weight a : ℂ) • b.coord a := by
      apply b.ext
      intro c
      change b.repr ⁅planeH, b c⁆ a = (weight a : ℂ) * b.repr (b c) a
      rw [hA, map_smul]
      by_cases h : a = c
      · subst c
        rfl
      · simp [Basis.repr_self, Finsupp.single_apply, h, Ne.symm h]
    have hcoord : (weight a : ℂ) * b.repr u a = (j : ℂ) * b.repr u a := by
      have h := LinearMap.congr_fun hrow u
      change b.repr ⁅planeH, u⁆ a = (weight a : ℂ) * b.repr u a at h
      rw [hu, map_smul] at h
      exact h.symm
    exact (mul_eq_zero.mp (show ((weight a : ℂ) - (j : ℂ)) * b.repr u a = 0 by
      rw [sub_mul,hcoord,sub_self])).resolve_left (sub_ne_zero.mpr (Int.cast_injective.ne ha))
  rw [← b.linearCombination_repr u]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [map_smul,hC]
  by_cases h : weight a = j
  · rw [h,smul_comm]
  · simp [hzero a h]

end ClassicalFPP.SectionFour.RealPlane
