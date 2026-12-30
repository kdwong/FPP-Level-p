import AlgebraicFPP.ExteriorLine

/-! Projection of the compact highest weight to a direct factor.
It is enough to evaluate the original highest weight on elements
of the Cartan whose second projection vanishes. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour TauCeti.Comodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

namespace ClassicalFPP
open SectionSeven

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ A₁ A₂ B g₀ : Type}
  [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀] [LieAlgebra ℝ g₀]
  [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  {C : BottomLayerCartan D Q}
  {φ : B →ₐc[ℂ] (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))}
  {σ : CompactType A₂}

local notation "Bprod" => ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ B
local notation "𝔨₀" => AlgebraicGroupLieAlgebra ℂ (Bprod)
local notation "pr₁" => coordinateTangentMap (A := ℂ ⊗[ℝ] A₁)
  (B := Bprod) (productCoordinateInl A₁ A₂)
local notation "pr₂" => coordinateTangentMap (A := ℂ ⊗[ℝ] A₂)
  (B := Bprod) (productCoordinateInr A₁ A₂)

/-- The first projection of η is ν. The definition allows a
finite central kernel in the product map. -/
def FirstProjection (C : BottomLayerCartan D Q) (L : 𝔨 →ₗ⁅ℂ⁆ 𝔨₀)
    (η ν : Dual ℂ D.h) : Prop :=
  ∀ H : D.h, ∃ U : D.h,
    pr₁ (L (C.tangent U)) = pr₁ (L (C.tangent H)) ∧
    pr₂ (L (C.tangent U)) = 0 ∧ η U = ν H

namespace ExteriorCartan

variable [P.pairCoordinates.Presentation] [Q.ambientPair.Presentation]

/-- Any tensor factorization of the given type determines the
complementary highest weight by projection. -/
theorem from_projection (C : BottomLayerCartan D Q)
    (L : 𝔨 →ₗ⁅ℂ⁆ 𝔨₀)
    (hL : ∀ Y : 𝔨, coordinateTangentMap (A := B) (B := Bprod) φ (L Y) = Y)
    {η ν : Dual ℂ D.h} (hp : FirstProjection C L η ν)
    (hi : Function.Injective φ) (T : LeviCompactType B)
    (hT : C.IsLeviHighestWeight T η)
    {τ : CompactType A₁} {σ : CompactType A₂}
    (h₀ : IsRationalProductCompactType τ σ (liftedType φ.toCoalgHom hi T)) :
    ∃ S : ExteriorCartan C φ σ (η - ν), ∀ Y, S.lift Y = L Y := by
  let _ := τ.action
  let _ := σ.action
  let : Nontrivial (Fin τ.dim → ℂ) := τ.simple.1
  let : Nontrivial (Fin σ.dim → ℂ) := σ.simple.1
  let ρ := lieAction (B := ℂ ⊗[ℝ] A₁) (Fin τ.dim → ℂ)
  let ψ := lieAction (B := ℂ ⊗[ℝ] A₂) (Fin σ.dim → ℂ)
  obtain ⟨μ,x,hx,hd,hu⟩ := C.exists_highest_of_differential (ρ.comp ((pr₁).comp L))
  obtain ⟨ξ,v,hv,he,hv'⟩ := C.exists_highest_of_differential (ψ.comp ((pr₂).comp L))
  let S : ExteriorCartan C φ σ ξ := ⟨L,hL,v,hv,he,hv'⟩
  have hf : S.FirstHighest τ μ := ⟨x,hx,hd,hu⟩
  have ha := C.leviHighestWeight_unique T hT (S.tensor_highest hf hi T h₀)
  have hm : μ = ν := by
    apply LinearMap.ext
    intro H
    obtain ⟨U,h₁,h₂,h₃⟩ := hp H
    have hu' : μ U = μ H := by
      apply smul_left_injective ℂ hx
      exact (hd U).symm.trans ((congrArg (fun Z ↦ ρ Z x) h₁).trans (hd H))
    have hv0 : ξ U = 0 := by
      apply smul_left_injective ℂ hv
      refine (he U).symm.trans (Eq.trans ?_ (zero_smul ℂ v).symm)
      change ψ (pr₂ (L (C.tangent U))) v = 0
      rw [h₂,map_zero]
      rfl
    rw [ha,LinearMap.add_apply,hu',hv0,add_zero] at h₃
    exact h₃
  have hξ : ξ = η - ν := by rw [ha,hm,add_sub_cancel_left]
  subst ξ
  exact ⟨S,fun _ ↦ rfl⟩

end ExteriorCartan
end ClassicalFPP
