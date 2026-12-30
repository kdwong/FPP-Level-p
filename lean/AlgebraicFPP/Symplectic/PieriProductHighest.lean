import AlgebraicFPP.Symplectic.PieriProductFactors
import AlgebraicFPP.Symplectic.PieriRows
import ClassicalFPP.CompactHeckeComodule

/-! The torus and unipotent equations for the factors of a simple compact type. -/

noncomputable section
open WithConv LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct BigOperators
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 640000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitaryPieri
attribute [local instance 100] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp

local notation "A[" r "]" => compactSymplecticCoordinateAlgebra r
local notation "G[" r "]" => Matrix.GeneralLinearGroup (Fin r) ℂ
local notation "V[" r "]" => Fin r → ℂ

open Matrix UnitaryCompactCoordinates

private theorem row_highest {n : ℕ} {W U : Type} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup U] [Module ℂ U] (τ : CompactType A[n]) (a : Fin n → ℤ)
    (e : ((Fin τ.dim → ℂ) ⊗[ℂ] W) ≃ₗ[ℂ] U) (c : G[n] → Module.End ℂ U)
    (he : ∀ g x y, c g (e (x ⊗ₜ[ℂ] y)) = e (act τ.action g x ⊗ₜ[ℂ] y))
    (v : U) (hv : v ≠ 0)
    (hd : ∀ (g : G[n]) (t : Fin n → ℂˣ), g.val = diagonal (fun i ↦ (t i : ℂ)) →
      c g v = (∏ i, (t i : ℂ) ^ a i) • v)
    (hu : ∀ g : G[n], IsUpperUnipotent g → c g v = v) :
    RowHighest τ a := by
  obtain ⟨f,hf⟩ : ∃ f : W →ₗ[ℂ] ℂ, LinearMap.tensorComponent f (e.symm v) ≠ 0 := by
    by_contra! hz
    have h0 : e.symm v = 0 := CompactHecke.tensor_eq_of_components
      (fun f ↦ (hz f).trans (map_zero _).symm)
    exact hv (e.symm.injective (h0.trans (map_zero e.symm).symm))
  let T := (LinearMap.tensorComponent f).comp e.symm.toLinearMap
  have equiv (g : G[n]) (w : U) : act τ.action g (T w) = T (c g w) := by
    obtain ⟨z,rfl⟩ := e.surjective w
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y =>
      rw [he]
      simp only [T, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
        LinearMap.tensorComponent_tmul, map_smul]
  refine ⟨T v,hf,?_,?_⟩
  · intro g t ht
    rw [equiv, hd g t ht, map_smul]
  intro g hg
  rw [equiv, hu g hg]

private theorem one_upper (n : ℕ) : IsUpperUnipotent (1 : G[n]) := by
  refine ⟨fun i ↦ Matrix.one_apply_eq i, fun i j h ↦ Matrix.one_apply_ne (ne_of_gt h)⟩

variable {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀] {p q : ℕ}
    {C : UnitaryCompactCoordinates A₀ p q} {τ : CompactType A₀}

theorem Factors.highest (D : Factors C τ) {a : Fin p → ℤ} {b : Fin q → ℤ}
    (h : C.HasHighestWeight τ (rows a b)) : RowHighest D.left a ∧ RowHighest D.right b := by
  obtain ⟨a',b',ha,hb,v,hv,hd,hu⟩ := h
  have ea : a = a' := funext fun i ↦ Int.cast_injective (α := ℝ) (ha i)
  have eb : b = b' := funext fun j ↦ Int.cast_injective (α := ℝ) (hb j)
  subst a' b'
  constructor
  · refine row_highest D.left a D.equiv
      (fun g ↦ atPoint (C.points.symm (g,1)).ofConv τ.action) ?_ v hv ?_ ?_
    · intro g x y
      rw [D.action, act_one]
    · intro g t ht
      have h₀ := hd (C.points.symm (g,1)) t (fun _ ↦ 1)
        (by rw [C.points.apply_symm_apply]; exact ht)
        (by rw [C.points.apply_symm_apply]; simp [diagonal_one])
      simpa using h₀
    intro g hg
    exact hu (C.points.symm (g,1)) (by rw [C.points.apply_symm_apply]; exact hg)
      (by rw [C.points.apply_symm_apply]; exact one_upper _)
  refine row_highest D.right b ((TensorProduct.comm ℂ _ _).trans D.equiv)
    (fun h ↦ atPoint (C.points.symm (1,h)).ofConv τ.action) ?_ v hv ?_ ?_
  · intro g x y
    simp only [LinearEquiv.trans_apply, TensorProduct.comm_tmul, D.action, act_one]
  · intro g s hs
    have h₀ := hd (C.points.symm (1,g)) (fun _ ↦ 1) s
      (by rw [C.points.apply_symm_apply]; simp [diagonal_one])
      (by rw [C.points.apply_symm_apply]; exact hs)
    simpa using h₀
  intro g hg
  exact hu (C.points.symm (1,g)) (by rw [C.points.apply_symm_apply]; exact one_upper _)
    (by rw [C.points.apply_symm_apply]; exact hg)

end ClassicalFPP.UnitaryPieri
