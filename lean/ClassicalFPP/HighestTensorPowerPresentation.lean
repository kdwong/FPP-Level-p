import ClassicalFPP.SectionFiveTensorHighestCoefficient
import Mathlib.Algebra.Lie.Weights.Chain
import Mathlib.LinearAlgebra.Dual.Basis
import TauCeti.Algebra.Lie.UniversalEnveloping.Module

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LieAlgebra LieModule Langlands.RealCoveringGroups
open TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct

namespace ClassicalFPP

universe u

variable {g M E I : Type*} [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
  [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
  [LieRingModule g M] [LieModule ℂ g M] [LieRingModule g E] [LieModule ℂ g E]

variable (h n : LieSubalgebra ℂ g)
local notation "U" => UniversalEnvelopingAlgebra ℂ n

/-- If a finite-dimensional dual module is presented by positive
root powers, any coefficient vector killed by those powers gives a
highest tensor with the specified coefficient. -/
theorem exists_tensor_highestWeight_of_positivePowerPresentation
    (x : I → n) (m : I → ℕ)
    (κ ν : Module.Dual ℂ h) (φ : Module.Dual ℂ M) (w : E) (hw : w ≠ 0)
    (hnorm : ∀ H : h, ∀ X ∈ n, ⁅(H : g), X⁆ ∈ n)
    (hκ : ∀ H : h, ⁅(H : g), φ⁆ = κ H • φ)
    (hν : ∀ H : h, ⁅(H : g), w⁆ = ν H • w)
    (hp : ∀ i, (LieModule.toEnd ℂ g E (x i : g) ^ m i) w = 0)
    (hpresentation :
      letI := asModule ℂ n (Module.Dual ℂ M)
      let N := Submodule.span U (Set.range fun i ↦ (UniversalEnvelopingAlgebra.ι ℂ (x i) : U) ^ m i)
      ∃ e : (U ⧸ N) ≃ₗ[U] Module.Dual ℂ M, e (N.mkQ 1) = φ) :
    ∃ t : M ⊗[ℂ] E, IsHighestWeightVector h n (ν - κ) t ∧
      SectionFive.tensorDualHomLinearEquiv M E t φ = w := by
  letI := asModule ℂ n (Module.Dual ℂ M)
  letI := asModule ℂ n E
  letI := isScalarTower_asModule ℂ n (Module.Dual ℂ M)
  letI := isScalarTower_asModule ℂ n E
  let N := Submodule.span U (Set.range fun i ↦ (UniversalEnvelopingAlgebra.ι ℂ (x i) : U) ^ m i)
  obtain ⟨e, he⟩ := hpresentation
  have hkill : N ≤ (LinearMap.toSpanSingleton U E w).ker := by
    apply Submodule.span_le.mpr
    rintro a ⟨i, rfl⟩
    apply LinearMap.mem_ker.mpr
    change (UniversalEnvelopingAlgebra.ι ℂ (x i) : U) ^ m i • w = 0
    have hpow (j : ℕ) :
        (UniversalEnvelopingAlgebra.ι ℂ (x i) : U) ^ j • w =
          (LieModule.toEnd ℂ g E (x i : g) ^ j) w := by
      induction j with
      | zero => simp
      | succ j hj =>
          rw [pow_succ', mul_smul, hj, asModule_ι_smul, pow_succ']
          rfl
    rw [hpow, hp]
  let p := N.liftQ (LinearMap.toSpanSingleton U E w) hkill
  let F : Module.Dual ℂ M →ₗ[U] E := p.comp e.symm.toLinearMap
  let f := F.restrictScalars ℂ
  have hf : f φ = w := by
    change p (e.symm φ) = w
    rw [← he, e.symm_apply_apply]
    exact one_smul U w
  have hcyc : LieSubmodule.lieSpan ℂ n {φ} = ⊤ := by
    let e₀ := lieSubmoduleOrderIso (asModule_ι_smul ℂ n (Module.Dual ℂ M))
    apply e₀.injective
    rw [map_top, lieSubmoduleOrderIso_lieSpan]
    apply top_unique
    intro v _
    obtain ⟨q, rfl⟩ := e.surjective v
    obtain ⟨a, rfl⟩ := N.mkQ_surjective q
    rw [show e (N.mkQ a) = a • φ by rw [← he, ← e.map_smul, ← N.mkQ.map_smul]; simp]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  have hcov (X : g) (hX : X ∈ n) (ψ : Module.Dual ℂ M) : ⁅X, f ψ⁆ = f ⁅X, ψ⁆ := by
    let Y : n := ⟨X, hX⟩
    have h := F.map_smul (UniversalEnvelopingAlgebra.ι ℂ Y) ψ
    change ⁅X, f ψ⁆ = f ⁅X, ψ⁆
    rw [asModule_ι_smul, asModule_ι_smul] at h
    exact h.symm
  obtain ⟨t, ht, heval⟩ := SectionFive.exists_tensor_highestWeight_with_coefficient h n κ ν φ hcyc hnorm f
    (hf.symm ▸ hw) hcov hκ (fun H ↦ hf.symm ▸ hν H)
  exact ⟨t, ht, (LinearMap.congr_fun heval φ).trans hf⟩

/-- For a fixed finite-dimensional second factor, one finite bound
suffices for the positive root powers in any such presentation. -/
theorem exists_rootPowerBound_for_highestTensor
    [Fintype I] [h.IsCartanSubalgebra] [IsTriangularizable ℂ h E] (x : I → n)
    (α : I → Module.Dual ℂ h) (hα : ∀ i, α i ≠ 0)
    (hx : ∀ i, ((x i : n) : g) ∈ rootSpace h (α i : h → ℂ)) :
    ∃ d : ℕ, ∀ (m : I → ℕ), (∀ i, d ≤ m i) →
      ∀ i, (LieModule.toEnd ℂ g E (x i : g) ^ m i : Module.End ℂ E) = 0 := by
  classical
  have hn i : IsNilpotent (LieModule.toEnd ℂ g E (x i : g)) :=
    LieModule.isNilpotent_toEnd_of_mem_rootSpace (M := E) h
      (fun hz ↦ hα i (DFunLike.coe_injective hz)) (hx i)
  choose k hk using hn
  refine ⟨Finset.univ.sup k, fun m hm i ↦ ?_⟩
  have hi : k i ≤ m i := (Finset.le_sup (f := k) (Finset.mem_univ i)).trans (hm i)
  rw [← Nat.add_sub_of_le hi, pow_add, hk i, zero_mul]

omit [FiniteDimensional ℂ E] in
/-- An invariant tensor is determined by its coefficient on a cyclic
vector of the dual of its first factor. -/
theorem invariantTensor_eq_of_cyclicDualCoefficient (n : LieSubalgebra ℂ g)
    (φ : Module.Dual ℂ M) (hφ : LieSubmodule.lieSpan ℂ n {φ} = ⊤)
    (s t : M ⊗[ℂ] E)
    (hs : ∀ X ∈ n, ⁅X, s⁆ = 0) (ht : ∀ X ∈ n, ⁅X, t⁆ = 0)
    (he : SectionFive.tensorDualHomLinearEquiv M E s φ =
      SectionFive.tensorDualHomLinearEquiv M E t φ) :
    s = t := by
  let e := SectionFive.tensorDualHomLieEquiv (g := g) (M := M) (E := E)
  let f := e (s - t)
  have hf : f φ = 0 := by
    change (e (s - t)) φ = 0
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    exact he
  have hfn (X : g) (hX : X ∈ n) : ⁅X, f⁆ = 0 := by
    change ⁅X, e (s - t)⁆ = 0
    calc
      _ = e ⁅X, s - t⁆ := (e.map_lie X (s - t)).symm
      _ = 0 := by rw [lie_sub, hs X hX, ht X hX, sub_self, map_zero]
  have hf₀ := SectionFive.covariant_map_zero_of_cyclic n φ hφ f hf hfn
  apply sub_eq_zero.mp
  exact e.injective (hf₀.trans e.map_zero.symm)

omit [FiniteDimensional ℂ E] in
/-- Contraction of a tensor annihilated by a Lie algebra element intertwines
the powers of that element on the contragredient and on the second factor. -/
theorem tensorDualCoefficient_liePow
    (Y : g) (t : M ⊗[ℂ] E) (ht : ⁅Y, t⁆ = 0)
    (φ : Module.Dual ℂ M) (m : ℕ) :
    (LieModule.toEnd ℂ g E Y ^ m) (SectionFive.tensorDualHomLinearEquiv M E t φ) =
      SectionFive.tensorDualHomLinearEquiv M E t
        ((LieModule.toEnd ℂ g (Module.Dual ℂ M) Y ^ m) φ) := by
  let e := SectionFive.tensorDualHomLieEquiv (g := g) (M := M) (E := E)
  let f := e t
  have hf : ⁅Y, f⁆ = 0 := by
    change ⁅Y, e t⁆ = 0
    calc
      _ = e ⁅Y, t⁆ := (e.map_lie Y t).symm
      _ = 0 := by rw [ht, map_zero]
  have hcomm (ψ : Module.Dual ℂ M) : ⁅Y, f ψ⁆ = f ⁅Y, ψ⁆ := by
    have h := LinearMap.congr_fun hf ψ
    rw [LieHom.lie_apply, LinearMap.zero_apply] at h
    exact sub_eq_zero.mp h
  change (LieModule.toEnd ℂ g E Y ^ m) (f φ) =
    f ((LieModule.toEnd ℂ g (Module.Dual ℂ M) Y ^ m) φ)
  induction m with
  | zero => simp
  | succ m hm =>
    simp only [pow_succ', Module.End.mul_apply]
    rw [hm]
    exact hcomm _

omit [FiniteDimensional ℂ E] in
/-- On a mapped tensor the dual coefficient is evaluated by pullback
in the first factor and by the given map in the second factor. -/
theorem tensorDualCoefficient_map
    {M' E' : Type*} [AddCommGroup M'] [Module ℂ M'] [FiniteDimensional ℂ M']
    [AddCommGroup E'] [Module ℂ E']
    (f : M →ₗ[ℂ] M') (p : E →ₗ[ℂ] E')
    (s : M ⊗[ℂ] E) (φ : Module.Dual ℂ M') :
    SectionFive.tensorDualHomLinearEquiv M' E' (TensorProduct.map f p s) φ =
      p (SectionFive.tensorDualHomLinearEquiv M E s (φ.comp f)) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul x y => simp only [TensorProduct.map_tmul, SectionFive.tensorDualHomLinearEquiv_tmul,
      LinearMap.comp_apply, map_smul]

omit [FiniteDimensional ℂ E] in
/-- Evaluation of invariant tensors agrees if their coefficients on a cyclic
dual vector agree modulo a Lie submodule killed by the evaluation. -/
theorem tensorEvaluation_eq_of_cyclicDualCoefficient_mod
    {F : Type*} [AddCommGroup F] [Module ℂ F]
    (n : LieSubalgebra ℂ g) (φ : Module.Dual ℂ M)
    (hφ : LieSubmodule.lieSpan ℂ n {φ} = ⊤)
    (s t : M ⊗[ℂ] E)
    (hs : ∀ X ∈ n, ⁅X, s⁆ = 0) (ht : ∀ X ∈ n, ⁅X, t⁆ = 0)
    (J : LieSubmodule ℂ n E) (a : M →ₗ[ℂ] E →ₗ[ℂ] F)
    (ha : ∀ m u, u ∈ J → a m u = 0)
    (h : SectionFive.tensorDualHomLinearEquiv M E s φ -
      SectionFive.tensorDualHomLinearEquiv M E t φ ∈ J) :
    TensorProduct.lift a s = TensorProduct.lift a t := by
  classical
  let e := SectionFive.tensorDualHomLieEquiv (g := g) (M := M) (E := E)
  let f := e (s - t)
  have hf (X : n) : ⁅(X : g), f⁆ = 0 := by
    change ⁅(X : g), e (s - t)⁆ = 0
    calc
      _ = e ⁅(X : g), s - t⁆ := (e.map_lie (X : g) (s - t)).symm
      _ = 0 := by rw [lie_sub, hs X X.property, ht X X.property, sub_self, map_zero]
  let K : LieSubmodule ℂ n (Module.Dual ℂ M) :=
    { J.toSubmodule.comap f with
      lie_mem := by
        intro X ψ hψ
        have he := LinearMap.congr_fun (hf X) ψ
        rw [LieHom.lie_apply, LinearMap.zero_apply] at he
        change f ⁅(X : g), ψ⁆ ∈ J
        rw [← sub_eq_zero.mp he]
        exact J.lie_mem (show f ψ ∈ J from hψ) }
  have hφK : φ ∈ K := by
    change e (s - t) φ ∈ J
    rw [map_sub, LinearMap.sub_apply]
    exact h
  have hK : LieSubmodule.lieSpan ℂ n {φ} ≤ K :=
    LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr hφK)
  have hj (ψ : Module.Dual ℂ M) : f ψ ∈ J := by
    apply hK
    rw [hφ]
    trivial
  let b := Module.finBasis ℂ M
  have hrepr : s - t = ∑ i, b i ⊗ₜ[ℂ] f (b.coord i) := by
    apply (SectionFive.tensorDualHomLinearEquiv M E).injective
    ext ψ
    change f ψ = (SectionFive.tensorDualHomLinearEquiv M E (∑ i, b i ⊗ₜ[ℂ] f (b.coord i))) ψ
    simp only [map_sum, LinearMap.sum_apply, SectionFive.tensorDualHomLinearEquiv_tmul]
    calc
      f ψ = f (∑ i, ψ (b i) • b.coord i) :=
        congrArg f (b.sum_dual_apply_smul_coord ψ).symm
      _ = _ := by simp only [map_sum, map_smul]
  apply sub_eq_zero.mp
  rw [← map_sub, hrepr, map_sum]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [TensorProduct.lift.tmul]
    exact ha (b i) (f (b.coord i)) (hj _)

end ClassicalFPP
