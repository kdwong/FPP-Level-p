import SharedGK.Modules.Basic
import AlgebraicFPP.SpinRotationGeneration
import AlgebraicFPP.SpinProductDerivative
import ClassicalFPP.SectionFiveDualIrreducible

/-! A tensor module is simple if the elementary planes on each factor
generate its full endomorphism algebra and occur independently. -/

noncomputable section
open Module Representation CliffordAlgebra Langlands.RealCoveringGroups
  Langlands.ClassicalAndExceptionalGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.Axes
open SpinClifford
variable {n c : ℕ}

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem PlaneGeneration.invariant {T : Fin n → Fin n → End ℂ V}
    (h : PlaneGeneration T) (M : Submodule ℂ W) (L : End ℂ V →ₗ[ℂ] End ℂ W)
    (hone : ∀ w, L 1 w = w)
    (hm : ∀ x y, L (x*y) = L x * L y)
    (hs : ∀ i j, i ≠ j → ∀ w ∈ M, L (T i j) w ∈ M) :
    ∀ x w, w ∈ M → L x w ∈ M := by
  let S : Submodule ℂ (End ℂ V) :=
    { carrier := {x | ∀ w ∈ M, L x w ∈ M}
      zero_mem' := by intro w _; simp
      add_mem' := fun hx hy w hw ↦ by
        rw [map_add,LinearMap.add_apply]
        exact M.add_mem (hx w hw) (hy w hw)
      smul_mem' := fun t _ hx w hw ↦ by
        rw [map_smul,LinearMap.smul_apply]
        exact M.smul_mem _ (hx w hw) }
  refine h S (fun w hw ↦ by rwa [hone]) ?_
  intro i j hij x hx w hw
  rw [hm,End.mul_apply]
  exact hs i j hij _ (hx w hw)

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem tensor_full_submodule (M : Submodule ℂ (V ⊗[ℂ] W))
    (hl : ∀ (T : End ℂ V) x, x ∈ M → T.rTensor W x ∈ M)
    (hr : ∀ (S : End ℂ W) x, x ∈ M → S.lTensor V x ∈ M) :
    M = ⊥ ∨ M = ⊤ := by
  by_cases h : M = ⊥
  · exact Or.inl h
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  let b := finBasis ℂ V
  let d := finBasis ℂ W
  let e := b.tensorProduct d
  have he : ∃ ij, e.coord ij x ≠ 0 := by
    by_contra! hs
    apply hne
    apply e.repr.injective
    ext ij
    exact hs ij
  obtain ⟨⟨i,j⟩,hij⟩ := he
  right
  refine top_unique fun y hy ↦ ?_
  clear hy
  induction y using TensorProduct.induction_on with
  | zero => exact M.zero_mem
  | add u v hu hv => exact M.add_mem hu hv
  | tmul v w =>
    let T := (b.coord i).smulRight v
    let S := (d.coord j).smulRight w
    have htw : (T.rTensor W).comp (S.lTensor V) =
        (e.coord (i,j)).smulRight (v ⊗ₜ[ℂ] w) := by
      refine TensorProduct.ext' fun p q ↦ ?_
      simp only [T,S,e,LinearMap.comp_apply,LinearMap.lTensor_tmul,LinearMap.rTensor_tmul,
        LinearMap.smulRight_apply,Basis.coord_apply,Basis.tensorProduct_repr_tmul_apply,
        TensorProduct.smul_tmul_smul,smul_eq_mul]
      rw [mul_comm]
    have hm : (T.rTensor W).comp (S.lTensor V) x ∈ M := hl T _ (hr S _ hx)
    rw [htw,LinearMap.smulRight_apply] at hm
    exact (M.smul_mem_iff hij).mp hm

variable {g : Type} [LieRing g] [LieAlgebra ℂ g]
    [Nontrivial (V ⊗[ℂ] W)]

theorem simple_pair_of_planes (π : g →ₗ⁅ℂ⁆ End ℂ (V ⊗[ℂ] W))
    {T : Fin n → Fin n → End ℂ V} {S : Fin c → Fin c → End ℂ W}
    (hT : PlaneGeneration T) (hS : PlaneGeneration S)
    (d : SpinPlanes n c → g)
    (hd : ∀ p, π (d p) = pairGenerator (firstGenerator T) (secondGenerator S) p) :
    letI := LieRingModule.compLieHom (V ⊗[ℂ] W) π
    letI := LieModule.compLieHom (V ⊗[ℂ] W) π
    LieModule.IsIrreducible ℂ g (V ⊗[ℂ] W) := by
  letI := LieRingModule.compLieHom (V ⊗[ℂ] W) π
  letI := LieModule.compLieHom (V ⊗[ℂ] W) π
  refine ⟨fun M ↦ ?_⟩
  have hm (p : SpinPlanes n c) (x : V ⊗[ℂ] W) (hx : x ∈ M) :
      pairGenerator (firstGenerator T) (secondGenerator S) p x ∈ M := by
    rw [← hd]
    exact (show ⁅d p,x⁆ ∈ M from M.lie_mem hx)
  have hl := hT.invariant M.toSubmodule (LinearMap.rTensorHom W)
    (fun x ↦ LinearMap.rTensor_id_apply W V x) (fun x y ↦ LinearMap.rTensor_mul W x y)
    (fun i j h x hx ↦ by
      change (T i j).rTensor W x ∈ M
      have e := hm (.inl ⟨(i,j),h⟩) x hx
      simp only [pairGenerator,firstGenerator,secondGenerator,LinearMap.lTensor_zero,add_zero] at e
      exact e)
  have hr := hS.invariant M.toSubmodule (LinearMap.lTensorHom V)
    (fun x ↦ LinearMap.lTensor_id_apply V W x) (fun x y ↦ LinearMap.lTensor_mul V x y)
    (fun i j h x hx ↦ by
      change (S i j).lTensor V x ∈ M
      have e := hm (.inr ⟨(i,j),h⟩) x hx
      simp only [pairGenerator,firstGenerator,secondGenerator,LinearMap.rTensor_zero,zero_add] at e
      exact e)
  rcases tensor_full_submodule M.toSubmodule hl hr with he | he
  · exact Or.inl (LieSubmodule.toSubmodule_injective he)
  · exact Or.inr (LieSubmodule.toSubmodule_injective he)

end ClassicalFPP.SectionSeven.Axes
