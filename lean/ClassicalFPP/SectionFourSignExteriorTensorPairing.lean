import ClassicalFPP.SectionFourSignExteriorDuality

/-! Invariant pairing of the two complementary exterior columns. -/

noncomputable section

open Module Representation WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n a b c d : ℕ}
local notation "V₀" => Fin n → ℂ
local notation "A" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n
local notation "E[" k "]" => (⋀[ℂ]^k V₀)

private local instance exteriorFinite (i : ℕ) : FiniteDimensional ℂ E[i] :=
  Module.Finite.of_basis ((Pi.basisFun ℂ (Fin n)).exteriorPower i)

private local instance exteriorTensorAddCommGroup (i j : ℕ) :
    AddCommGroup (E[i] ⊗[ℂ] E[j]) := TensorProduct.addCommGroup

/-- Each column pairs with the complementary column by exterior
multiplication into the top power. The two evaluations are multiplied. -/
def signExteriorTensorVolumePair (ω : Module.Dual ℂ E[a + d]) (η : Module.Dual ℂ E[b + c]) :
    (E[a] ⊗[ℂ] E[b]) →ₗ[ℂ] Module.Dual ℂ (E[c] ⊗[ℂ] E[d]) :=
  (TensorProduct.dualDistrib ℂ E[c] E[d]).comp
    ((TensorProduct.map (exteriorVolumePair η) (exteriorVolumePair ω)).comp
      (TensorProduct.comm ℂ E[a] E[b]).toLinearMap)

theorem signExteriorTensorVolumePair_tmul
    (ω : Module.Dual ℂ E[a + d]) (η : Module.Dual ℂ E[b + c])
    (x : E[a]) (y : E[b]) (u : E[c]) (v : E[d]) :
    signExteriorTensorVolumePair ω η (x ⊗ₜ[ℂ] y) (u ⊗ₜ[ℂ] v) =
      η (wedgeProduct y u) * ω (wedgeProduct x v) := by
  simp only [signExteriorTensorVolumePair, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.comm_tmul, TensorProduct.map_tmul, TensorProduct.dualDistrib_apply,
    exteriorVolumePair_apply]

/-- Two nonzero volume forms give a perfect pairing of the two
complementary exterior tensors. -/
def signExteriorTensorVolumeEquiv
    (h1 : Module.finrank ℂ V₀ = a + d) (h2 : Module.finrank ℂ V₀ = b + c)
    (ω : Module.Dual ℂ E[a + d]) (hω : ω ≠ 0)
    (η : Module.Dual ℂ E[b + c]) (hη : η ≠ 0) :
    (E[a] ⊗[ℂ] E[b]) ≃ₗ[ℂ] Module.Dual ℂ (E[c] ⊗[ℂ] E[d]) :=
  ((TensorProduct.comm ℂ E[a] E[b]).trans
    (TensorProduct.congr (exteriorVolumeDuality h2 η hη) (exteriorVolumeDuality h1 ω hω))).trans
    (TensorProduct.dualDistribEquiv ℂ E[c] E[d])

theorem signExteriorTensorVolumeEquiv_apply
    (h1 : Module.finrank ℂ V₀ = a + d) (h2 : Module.finrank ℂ V₀ = b + c)
    (ω : Module.Dual ℂ E[a + d]) (hω : ω ≠ 0)
    (η : Module.Dual ℂ E[b + c]) (hη : η ≠ 0) (z : E[a] ⊗[ℂ] E[b]) :
    signExteriorTensorVolumeEquiv h1 h2 ω hω η hη z = signExteriorTensorVolumePair ω η z := rfl

/-- Pairing against two coordinate wedges extracts the coefficient of
the two complementary wedges, up to a nonzero scalar. -/
theorem signExteriorTensorVolumePair_complCoord
    (h1 : Module.finrank ℂ V₀ = a + d) (h2 : Module.finrank ℂ V₀ = b + c)
    (ω : Module.Dual ℂ E[a + d]) (hω : ω ≠ 0)
    (η : Module.Dual ℂ E[b + c]) (hη : η ≠ 0) (B : Basis (Fin n) ℂ V₀)
    (S₁ : Set.powersetCard (Fin n) a) (S₂ : Set.powersetCard (Fin n) b)
    (T₁ : Set.powersetCard (Fin n) c) (T₂ : Set.powersetCard (Fin n) d)
    (hS₁ : S₁.val = T₂.valᶜ) (hS₂ : S₂.val = T₁.valᶜ) :
    ∃ t : ℂ, t ≠ 0 ∧
      signExteriorTensorVolumePair ω η (B.exteriorPower a S₁ ⊗ₜ[ℂ] B.exteriorPower b S₂) =
        t • ((B.exteriorPower c).tensorProduct (B.exteriorPower d)).coord (T₁, T₂) := by
  classical
  obtain ⟨h₁, e₁⟩ := exteriorVolumePair_compl_coord B h1 T₂ S₁ hS₁ ω hω
  obtain ⟨h₂, e₂⟩ := exteriorVolumePair_compl_coord B h2 T₁ S₂ hS₂ η hη
  let t₁ := ω (wedgeProduct (B.exteriorPower a S₁) (B.exteriorPower d T₂))
  let t₂ := η (wedgeProduct (B.exteriorPower b S₂) (B.exteriorPower c T₁))
  let β := (B.exteriorPower c).tensorProduct (B.exteriorPower d)
  refine ⟨t₂ * t₁, mul_ne_zero h₂ h₁, ?_⟩
  apply β.ext
  rintro ⟨U, V⟩
  rw [show β (U, V) = B.exteriorPower c U ⊗ₜ[ℂ] B.exteriorPower d V from
    Module.Basis.tensorProduct_apply' _ _ _, signExteriorTensorVolumePair_tmul]
  have e₁' := LinearMap.congr_fun e₁ (B.exteriorPower d V)
  have e₂' := LinearMap.congr_fun e₂ (B.exteriorPower c U)
  rw [exteriorVolumePair_apply] at e₁' e₂'
  rw [e₁', e₂']
  simp only [LinearMap.smul_apply, Basis.coord_apply, Basis.tensorProduct_repr_tmul_apply,
    smul_eq_mul]
  ring

private theorem exteriorVolume_eval_after_action {i j : ℕ}
    (h : Module.finrank ℂ V₀ = i + j) (ω : Module.Dual ℂ E[i + j]) (p : A →ₐ[ℂ] ℂ)
    (x : E[i]) (y : E[j]) :
    let g := atPoint p (centralNativeCompactDefining n)
    ω (wedgeProduct (exteriorPower.map i g x) (exteriorPower.map j g y)) =
      g.det * ω (wedgeProduct x y) := by
  intro g
  rw [← wedgeProduct_natural]
  change ω (exteriorPower.map (i + j) (atPoint p (centralNativeCompactDefining n)) (wedgeProduct x y)) = _
  rw [← exteriorPower_atPoint, topExterior_atPoint_of_finrank_eq (centralNativeCompactDefining n)
    (i + j) h p, map_smul, smul_eq_mul]

/-- The two volume factors cancel the two inverse-determinant twists.
The pairing is invariant under the actual compact point actions. -/
theorem signExteriorTensorVolumePair_invariant
    (h1 : Module.finrank ℂ V₀ = a + d) (h2 : Module.finrank ℂ V₀ = b + c)
    (ω : Module.Dual ℂ E[a + d]) (η : Module.Dual ℂ E[b + c]) (p : A →ₐ[ℂ] ℂ)
    (z : E[a] ⊗[ℂ] E[b]) (w : E[c] ⊗[ℂ] E[d]) :
    signExteriorTensorVolumePair ω η
      (atPoint p (centralNativeExteriorTensorDetInverse n a b) z)
      (atPoint p (centralNativeExteriorTensorDetInverse n c d) w) =
    signExteriorTensorVolumePair ω η z w := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul x y =>
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul u v =>
      rw [exteriorTensorDetInverse_atPoint, exteriorTensorDetInverse_atPoint]
      simp only [map_smul, LinearMap.smul_apply, signExteriorTensorVolumePair_tmul,
        smul_eq_mul]
      rw [exteriorVolume_eval_after_action h2, exteriorVolume_eval_after_action h1]
      let χ := p (((centralNativeDeterminant n)⁻¹ : GroupLike ℂ A) : A)
      let z := (atPoint p (centralNativeCompactDefining n)).det
      let r := η (wedgeProduct y u) * ω (wedgeProduct x v)
      calc
        _ = (χ * z) * (χ * z) * r := by dsimp only [χ, z, r]; ring
        _ = r := by simp only [show χ * z = 1 from centralNativeDetInverse_mul_det p, one_mul]
        _ = _ := rfl

/-- The two-column pairing identifies the action on the first tensor
with the contragredient action on linear forms on the second tensor. -/
theorem signExteriorTensorVolumePair_atPoint
    (h1 : Module.finrank ℂ V₀ = a + d) (h2 : Module.finrank ℂ V₀ = b + c)
    (ω : Module.Dual ℂ E[a + d]) (η : Module.Dual ℂ E[b + c]) (p : WithConv (A →ₐ[ℂ] ℂ))
    (z : E[a] ⊗[ℂ] E[b]) (w : E[c] ⊗[ℂ] E[d]) :
    signExteriorTensorVolumePair ω η
      (atPoint p.ofConv (centralNativeExteriorTensorDetInverse n a b) z) w =
    signExteriorTensorVolumePair ω η z
      (atPoint (p⁻¹).ofConv (centralNativeExteriorTensorDetInverse n c d) w) := by
  let W := centralNativeExteriorTensorDetInverse n c d
  have h := signExteriorTensorVolumePair_invariant h1 h2 ω η p.ofConv z (atPoint (p⁻¹).ofConv W w)
  change signExteriorTensorVolumePair ω η
      (atPoint p.ofConv (centralNativeExteriorTensorDetInverse n a b) z)
      (atPoint p.ofConv W (atPoint (p⁻¹).ofConv W w)) = _ at h
  rw [← atPoint_convMul, mul_inv_cancel, atPoint_convOne] at h
  exact h

end ClassicalFPP.SectionFour
