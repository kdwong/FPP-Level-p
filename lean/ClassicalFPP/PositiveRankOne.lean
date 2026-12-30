import SharedGK.Modules.Basic
import ClassicalFPP.PositiveMinimum
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The rank of a nonnegative eigenform with the extremal eigenvalue. -/
noncomputable section
open Set Metric
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 1900
namespace ClassicalFPP.PositiveResolvent

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

variable [FiniteDimensional ℝ V] {B : LinearMap.BilinForm ℝ V} {u : Module.Dual ℝ V}

theorem represented_by (hs : LinearMap.BilinForm.IsSymm B)
    (hk : LinearMap.ker B ≤ LinearMap.ker u) : ∃ y, B y = u := by
  have h : u ∈ (LinearMap.ker B).dualAnnihilator :=
    (Submodule.mem_dualAnnihilator u).mpr fun x hx ↦ LinearMap.mem_ker.mp (hk hx)
  rw [LinearMap.dualAnnihilator_ker_eq_range_flip] at h
  obtain ⟨y,hy⟩ := h
  refine ⟨y,?_⟩
  rw [← hy]
  exact LinearMap.ext fun z ↦ hs.eq y z

theorem square_subtraction (hs : LinearMap.BilinForm.IsSymm B)
    (hb : ∀ v, 0 ≤ B v v) (hu : u ≠ 0) {y : V} (hy : B y = u) :
    0 < u y ∧ (∀ v, 0 ≤ (u y • B - square u) v v) ∧
      y ∈ LinearMap.ker (u y • B - square u) := by
  have hpos : 0 < u y := by
    rw [← hy]
    exact (hb y).lt_of_ne fun h ↦ hu (hy.symm.trans
      (LinearMap.mem_ker.mp (null_ker hs hb h.symm)))
  refine ⟨hpos,fun v ↦ ?_,LinearMap.mem_ker.mpr ?_⟩
  · apply nonneg_of_mul_nonneg_right _ hpos
    have he : u y * ((u y • B - square u) v v) =
        B (u y • v - u v • y) (u y • v - u v • y) := by
      simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
        square_apply,hs.eq v y,hy]
      ring
    rw [he]
    exact hb _
  rw [LinearMap.sub_apply,LinearMap.smul_apply,hy,sub_eq_zero]
  rfl

variable {ι : Type*} [Fintype ι] (A : ι → Module.End ℝ V)
  (p l : ι → ℝ)

theorem rank_one (hp : ∀ i, 0 < p i) (hu : u ≠ 0)
    (hk : ∀ N : Submodule ℝ V, N ≠ ⊤ → (∀ i, ∀ x ∈ N, A i x ∈ N) → N ≤ LinearMap.ker u)
    (hs : LinearMap.BilinForm.IsSymm B) (hb : ∀ v, 0 ≤ B v v) (hn : B ≠ 0)
    {s : ℝ} (he : diffusion A p l B = s • B)
    (hu' : diffusion A p l (square u) = s • square u) :
    ∃ a : ℝ, 0 < a ∧ square u = a • B := by
  have key (C : LinearMap.BilinForm ℝ V) (hs' : LinearMap.BilinForm.IsSymm C)
      (hc : ∀ v, 0 ≤ C v v) (hc' : C ≠ 0) (he' : diffusion A p l C = s • C) :
      LinearMap.ker C ≤ LinearMap.ker u :=
    hk _ (fun h ↦ hc' (LinearMap.ker_eq_top.mp h)) (invariant_ker A p l hp hs' hc he')
  obtain ⟨y,hy⟩ := represented_by hs (key B hs hb hn he)
  obtain ⟨hp',hb',hy'⟩ := square_subtraction hs hb hu hy
  refine ⟨u y,hp',Eq.symm (sub_eq_zero.mp ?_)⟩
  by_contra hc
  have hq : LinearMap.BilinForm.IsSymm (square u) :=
    ⟨fun x z ↦ mul_comm (u x) (u z)⟩
  have ht : LinearMap.BilinForm.IsSymm (u y • B - square u) :=
    (hs.smul _).sub hq
  have he' : diffusion A p l (u y • B - square u) = s • (u y • B - square u) := by
    let D := diffusion A p l
    have hh : D (u y • B) = s • (u y • B) :=
      (map_smul D (u y) B).trans ((congrArg (fun Q : LinearMap.BilinForm ℝ V ↦ u y • Q) he).trans
        (smul_comm (u y) s B))
    exact (map_sub D (u y • B) (square u)).trans
      ((congrArg₂ (fun Q Q' : LinearMap.BilinForm ℝ V ↦ Q - Q') hh hu').trans
        (smul_sub s (u y • B) (square u)).symm)
  exact hp'.ne' (LinearMap.mem_ker.mp (key _ ht hb' hc he' hy'))

end ClassicalFPP.PositiveResolvent
