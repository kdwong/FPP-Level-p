import ClassicalFPP.SeparatingPointRestriction
import ClassicalFPP.RationalTangent

/-! Differentiating a regular function known on the compact real points. -/

noncomputable section
open Module TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 2048

namespace ClassicalFPP.SectionSix

variable {K C V W : Type} [Group K] [CommRing C] [HopfAlgebra ℂ C]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {κ : K →* WithConv (C →ₐ[ℂ] ℂ)} {Y : AlgebraicGroupLieAlgebra ℂ C}

/-- The value v is the derivative in direction Y at the identity
of a regular extension of f. -/
def HasRegularDifferential (κ : K →* WithConv (C →ₐ[ℂ] ℂ))
    (Y : AlgebraicGroupLieAlgebra ℂ C) (f : K → V) (v : V) : Prop :=
  ∃ t : V ⊗[ℂ] C,
    (∀ k, LinearMap.tensorComponent (κ k).ofConv.toLinearMap t = f k) ∧
    LinearMap.tensorComponent (tangentFunctional C Y) t = v

namespace HasRegularDifferential
open private ClassicalFPP.RationalComodule.atPoint_combine from ClassicalFPP.RationalPoints
open private ClassicalFPP.RationalComodule.tangent_combine from ClassicalFPP.RationalTangent

variable {f g : K → V} {x y : V}

theorem unique (h : HasRegularDifferential κ Y f x) (h' : HasRegularDifferential κ Y f y)
    (hs : SeparatingPointFamily fun k ↦ (κ k).ofConv) : x = y := by
  obtain ⟨s, h₁, rfl⟩ := h
  obtain ⟨t, h₂, rfl⟩ := h'
  rw [tensor_eq_of_separatingPoints _ hs (x := s) (y := t) (fun k ↦ (h₁ k).trans (h₂ k).symm)]

theorem constant (κ : K →* WithConv (C →ₐ[ℂ] ℂ)) (Y : AlgebraicGroupLieAlgebra ℂ C) (x : V) :
    HasRegularDifferential κ Y (fun _ ↦ x) 0 := by
  have h := tangentFunctional_mul Y 1 1
  simp only [mul_one, ← Bialgebra.counitAlgHom_apply, map_one, one_mul] at h
  have hz : tangentFunctional C Y 1 = 0 := by
    exact add_left_cancel (show _ + tangentFunctional C Y 1 = _ + 0 from h.symm.trans (add_zero _).symm)
  exact ⟨x ⊗ₜ[ℂ] (1 : C), fun k ↦ by simp, by simp [hz]⟩

theorem orbit (κ : K →* WithConv (C →ₐ[ℂ] ℂ)) (Y : AlgebraicGroupLieAlgebra ℂ C)
    (c : TauCeti.Comodule ℂ C V) (x : V) :
    HasRegularDifferential κ Y (fun k ↦ pointRepresentation c (κ k) x)
      (letI := c; coactComponent (tangentFunctional C Y) x) :=
  ⟨c.coact x, fun _ ↦ rfl, rfl⟩

theorem add (h : HasRegularDifferential κ Y f x) (h' : HasRegularDifferential κ Y g y) :
    HasRegularDifferential κ Y (fun k ↦ f k + g k) (x + y) := by
  obtain ⟨s, h₁, rfl⟩ := h
  obtain ⟨t, h₂, rfl⟩ := h'
  exact ⟨s + t, fun k ↦ by rw [map_add, h₁, h₂], map_add _ _ _⟩

theorem map (h : HasRegularDifferential κ Y f x) (F : V →ₗ[ℂ] W) :
    HasRegularDifferential κ Y (fun k ↦ F (f k)) (F x) := by
  obtain ⟨s, h₁, rfl⟩ := h
  exact ⟨TensorProduct.map F LinearMap.id s, fun k ↦ by
    rw [LinearMap.tensorComponent_map, LinearMap.comp_id, h₁], LinearMap.tensorComponent_map _ _ _ _⟩

theorem tensor {g : K → W} {y : W} (h : HasRegularDifferential κ Y f x)
    (h' : HasRegularDifferential κ Y g y) :
    HasRegularDifferential κ Y (fun k ↦ f k ⊗ₜ[ℂ] g k)
      (x ⊗ₜ[ℂ] g 1 + f 1 ⊗ₜ[ℂ] y) := by
  obtain ⟨s, h₁, rfl⟩ := h
  obtain ⟨t, h₂, rfl⟩ := h'
  refine ⟨tensorCombine (s ⊗ₜ[ℂ] t), fun k ↦ by rw [ClassicalFPP.RationalComodule.atPoint_combine, h₁, h₂], ?_⟩
  rw [ClassicalFPP.RationalComodule.tangent_combine, ← h₁, ← h₂, map_one]
  rfl

/-- Product rule with one varying argument. -/
theorem apply {A : K → V →ₗ[ℂ] W} {B : V →ₗ[ℂ] W}
    (h : HasRegularDifferential κ Y f x)
    (hA : ∀ u, HasRegularDifferential κ Y (fun k ↦ A k u) (B u)) :
    HasRegularDifferential κ Y (fun k ↦ A k (f k)) (A 1 x + B (f 1)) := by
  obtain ⟨s, hs, rfl⟩ := h
  rw [← funext hs]
  clear hs
  induction s using TensorProduct.induction_on with
  | zero => simpa using constant κ Y (0 : W)
  | add s t hs ht =>
    simp only [map_add, add_add_add_comm (A 1 _) (A 1 _) (B _) (B _)]
    exact hs.add ht
  | tmul u c =>
    have hd : HasRegularDifferential κ Y (fun k ↦ (κ k).ofConv c) (tangentFunctional C Y c) :=
      ⟨(1 : ℂ) ⊗ₜ[ℂ] c, fun k ↦ by simp, by simp⟩
    have he := (hd.tensor (hA u)).map (TensorProduct.lid ℂ W).toLinearMap
    simpa only [LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply, map_smul,
      LinearEquiv.coe_coe, map_add, TensorProduct.lid_tmul] using he

theorem continuous_coefficient [TopologicalSpace K]
    (h : HasRegularDifferential κ Y f x) (hc : ∀ a, Continuous fun k ↦ (κ k).ofConv a)
    (l : Dual ℂ V) : Continuous fun k ↦ l (f k) := by
  obtain ⟨t, h₁, h₂⟩ := h.map l
  rw [show (fun k ↦ l (f k)) = _ from (funext h₁).symm]
  clear h₁ h₂
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]; exact continuous_const
  | add x y hx hy => simp only [map_add]; exact hx.add hy
  | tmul z c =>
    simp only [LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply, smul_eq_mul]
    exact (hc c).mul continuous_const

end HasRegularDifferential
end ClassicalFPP.SectionSix
