import SharedGK.Modules.Basic
import AlgebraicFPP.ReflectionCosets

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

open CategoryTheory
attribute [local instance 100] LieRing.ofAssociativeRing
namespace ABPTV
variable {K J : Type} [Group K] [Group J]

namespace ReflectionCosets
variable {i : K →* J} (C : ReflectionCosets i)
  {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ K V)

variable {G : ComplexAffineGroup K} {F : ComplexAffineGroup J}

/-- Left translation preserves regular functions. -/
theorem regular_left {u : J → ℂ} (hu : F.Regular u) (b : J) :
    F.Regular (fun a ↦ u (b*a)) := by
  obtain ⟨x,hx⟩ := hu
  refine ⟨TensorProduct.lid ℂ F.Coord (((F.point b).toLinearMap.rTensor F.Coord)
    (Coalgebra.comul x)),fun a ↦ ?_⟩
  dsimp only
  rw [← hx,F.point_mul]
  generalize Coalgebra.comul (R := ℂ) x = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y => simp [smul_eq_mul,mul_comm]

variable (p : F.Coord →ₐc[ℂ] G.Coord) (hp : Function.Surjective p)
  (hi : ∀ k b, G.point k (p b) = F.point (i k) b)
  (hd : F.Regular C.det)

include hp hi hd in
/-- The two idempotents (1 ± det)/2 extend the regular functions on
the two components independently. -/
theorem regular_cosets (u : J → ℂ)
    (h : G.Regular (fun k ↦ u (i k))) (h' : G.Regular (fun k ↦ u (i k * C.r))) :
    F.Regular u := by
  obtain ⟨c,hc⟩ := hd
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := h'
  obtain ⟨b,rfl⟩ := hp x
  obtain ⟨d,rfl⟩ := hp y
  let z := TensorProduct.rid ℂ F.Coord
    ((F.point C.r).toLinearMap.lTensor F.Coord (Coalgebra.comul d))
  have hz (a : J) : F.point a z = F.point (a * C.r) d := (F.point_mul a C.r d).symm
  refine ⟨(2 : ℂ)⁻¹ • ((1 + c) * b + (1 - c) * z), fun a ↦ ?_⟩
  simp only [map_smul,map_add,map_mul,map_sub,map_one,hc,smul_eq_mul]
  rcases C.either a with ⟨k,rfl⟩|⟨k,rfl⟩
  · rw [C.positive,← hi,hx]
    ring
  · rw [map_mul,C.positive,C.negative,hz,mul_assoc,C.square,mul_one,← hi,hy]
    ring

include hp hi hd in
theorem regular_value (hρ : G.IsRational ρ) (v : V × V) (f : Module.Dual ℂ V) :
    F.Regular (fun a ↦ f (C.value ρ a v)) := by
  refine C.regular_cosets p hp hi hd _ ?_ ?_
  · simpa only [C.value_pos] using hρ.2 v.1 f
  · simpa only [C.value_neg] using hρ.2 v.2 f

include hp hi hd in
theorem regular_induced (hρ : G.IsRational ρ) (v : V × V) (f : Module.Dual ℂ (V × V)) :
    F.Regular (fun a ↦ f (C.induced ρ a v)) := by
  obtain ⟨x,hx⟩ := C.regular_value ρ p hp hi hd hρ v (f.comp (LinearMap.inl ℂ V V))
  obtain ⟨y,hy⟩ := regular_left
    (C.regular_value ρ p hp hi hd hρ v (f.comp (LinearMap.inr ℂ V V))) C.r
  refine ⟨x+y,fun a ↦ ?_⟩
  simp only [map_add,hx,hy,LinearMap.comp_apply,C.induced_apply]
  rw [← map_add]
  simp

end ReflectionCosets
end ABPTV
end ClassicalFPP
