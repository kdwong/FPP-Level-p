import AlgebraicFPP.UnitarySingularHomogeneous

/-! Stability for the adjacent parabolic at a zero exponent. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitarySingular
attribute [local instance 100] LieRing.ofAssociativeRing

variable {I J : Type} [Fintype I] [DecidableEq I]
namespace Adjacent
variable (A : Adjacent I J)
local notation "M" => Matrix I I ℂ
namespace Corner

variable {A} (P : A.Corner)
  {l V : Type} [LieRing l] [LieAlgebra ℂ l] [AddCommGroup V] [Module ℂ V]
  (j : l →ₗ⁅ℂ⁆ Matrix I I ℂ) (hi : Function.Injective j) (ρ : l →ₗ⁅ℂ⁆ Module.End ℂ V)
  (H : l) (hH : j H = P.H) (w : I → ℂ) (f : V →ₗ[ℂ] ℂ)
  (hf : ∀ x, A.Upper (j x) → ∀ v, f (ρ x v) = (∑ i, w i * j x i i) * f v)

include hi hH hf in
/-- The upper space is stable under the parabolic containing the
adjacent rank-one factor. -/
theorem stable (hs : ∀ Y, A.Supported Y → ∃ y, j y = Y)
    (X : l) (hx : A.Supported (j X)) :
    ∀ v, v ∈ upperSpace (ρ H) f (w A.first) → ρ X v ∈ upperSpace (ρ H) f (w A.first) := by
  have hc := A.supported_one.sub P.supported
  obtain ⟨Y,hy⟩ := hs _ ((P.supported.mul hx).mul hc)
  obtain ⟨Z,hz⟩ := hs _ ((hc.mul hx).mul P.supported)
  have he : P.H * (1-P.H) = 0 := by rw [mul_sub,mul_one,P.square,sub_self]
  have eh : (1-P.H) * P.H = 0 := by rw [sub_mul,one_mul,P.square,sub_self]
  have h₁ : P.H * j Y = j Y := by rw [hy,← mul_assoc,← mul_assoc,P.square]
  have h₂ : j Y * P.H = 0 := by rw [hy,mul_assoc,eh,mul_zero]
  have h₃ : P.H * j Z = 0 := by rw [hz,← mul_assoc,← mul_assoc,he,zero_mul,zero_mul]
  have h₄ : j Z * P.H = j Z := by rw [hz,mul_assoc,P.square]
  have h₅ : ⁅P.H,j X⁆ = j Y - j Z := by
    rw [hy,hz,Ring.lie_def,mul_sub,sub_mul,sub_mul,mul_one,one_mul,mul_assoc]
    abel
  have h₆ : ⁅P.H,j (X-Y-Z)⁆ = (0 : ℂ) • j (X-Y-Z) := by
    rw [zero_smul,map_sub,map_sub,lie_sub,lie_sub,h₅,Ring.lie_def,Ring.lie_def,h₁,h₂,h₃,h₄]
    abel
  have hY : A.Supported (j Y) := hy.symm ▸ (P.supported.mul hx).mul hc
  have hZ : A.Supported (j Z) := hz.symm ▸ (hc.mul hx).mul P.supported
  intro v hv
  have hy' := P.homogeneous j hi ρ H hH w f hf Y hY 1 (.inr (.inr rfl))
    (by rw [Ring.lie_def,h₁,h₂,sub_zero,one_smul]) (by norm_num) v hv
  have hz' := P.homogeneous j hi ρ H hH w f hf Z hZ (-1) (.inl rfl)
    (by rw [Ring.lie_def,h₃,h₄,zero_sub,neg_one_smul]) (fun _ ↦ ⟨h₃,h₄⟩) v hv
  have hu := P.homogeneous j hi ρ H hH w f hf (X-Y-Z)
    (by rw [map_sub,map_sub]; exact (hx.sub hY).sub hZ)
    0 (.inr (.inl rfl)) h₆ (by norm_num) v hv
  have e := Submodule.add_mem _ (Submodule.add_mem _ hu hz') hy'
  simpa only [map_sub,LinearMap.sub_apply,sub_add_cancel] using e

end Corner
end Adjacent

end UnitarySingular

end ClassicalFPP
