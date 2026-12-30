import AlgebraicFPP.CompactLeviPositiveMap
import AlgebraicFPP.ExteriorCartan
import ClassicalFPP.RationalCompactGKModule
import ClassicalFPP.SectionEightRetainedWeights

/-! The compact tangent projection on the retained summand. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight

variable {n d : ℕ} {m : Fin n → ℤ} {hm : Antitone m}
  {hp : ∀ i j, m i % 2 = m j % 2} {t ε : ℤ}

local notation "S" => Sites.ofWeight m hm hp
local notation "S₀" => scalarSites d t
variable {A g A₁ g₁ : Type}
  [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] {P : CartanPair A g} {D : CompactWeightData P}
  [CommRing A₁] [HopfAlgebra ℝ A₁] [LieRing g₁] [LieAlgebra ℝ g₁]
  [FiniteDimensional ℝ g₁] [IsSemisimple ℝ g₁] {P₁ : CartanPair A₁ g₁} {D₁ : CompactWeightData P₁}
  (C : StarCoordinates D n) (C₁ : StarCoordinates D₁ d)

namespace Retains

variable (L : Retains (Sites.ofWeight m hm hp) d t)
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [IsKilling ℂ (ℂ ⊗[ℝ] g₁)]
  {A₂ B : Type} [CommRing A₂] [HopfAlgebra ℝ A₂]
  [CommRing B] [HopfAlgebra ℂ B] {Q : ProperThetaStableParabolic P B}
  {U : BottomLayerCartan D Q} {φ : B →ₐc[ℂ] (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))}
  {σ : CompactType A₂} {ζ : Module.Dual ℂ D.h}

open SectionFour RationalComodule TauCeti.Comodule
local notation "Bprod" => ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ B
local notation "𝔨₀" => AlgebraicGroupLieAlgebra ℂ (Bprod)
local notation "pr₁" => coordinateTangentMap (A := ℂ ⊗[ℝ] A₁)
  (B := Bprod) (productCoordinateInl A₁ A₂)
local notation "pr₂" => coordinateTangentMap (A := ℂ ⊗[ℝ] A₂)
  (B := Bprod) (productCoordinateInr A₁ A₂)
local notation "H₁" => L.compactRestriction C C₁
local notation "ι₁" => L.extendWeight C C₁

theorem compactRestriction_positive (α : D₁.h.root) :
    0 < (α.val ((H₁) D.positiveElement)).re ↔ 0 < (α.val D₁.positiveElement).re := by
  have hs : StrictAnti fun i ↦ (C₁.coords ((H₁) D.positiveElement) i).re := by
    intro i j hij
    simp only [compactRestriction,C₁.coords.apply_symm_apply]
    exact C.order (L.index_strictMono hij)
  obtain ⟨i,j,_,he⟩ := C₁.compact_root α
  change 0 < ((α.val.toLinear : Module.Dual ℂ D₁.h) ((H₁) D.positiveElement)).re ↔
    0 < ((α.val.toLinear : Module.Dual ℂ D₁.h) D₁.positiveElement).re
  rw [he,LinearMap.sub_apply,LinearMap.sub_apply,Complex.sub_re,Complex.sub_re,
    C₁.basis_apply,C₁.basis_apply,C₁.basis_apply,C₁.basis_apply,sub_pos,sub_pos]
  exact hs.lt_iff_gt.trans C₁.order.lt_iff_gt.symm

variable (F : ExteriorCartan U φ σ ζ)

/-- The projection of compact Cartan elements already determines
the compact highest weights and the vanishing on positive directions. -/
theorem first_highest (hD : D₁.HasKillingNorm)
    (V : 𝔨 →ₗ⁅ℂ⁆ 𝔨₀) (hV : ∀ Y, F.lift Y = V Y)
    (hc : ∀ H, pr₁ (V (U.tangent H)) = P₁.compactTangentEquiv ((H₁) H).val)
    (τ : CompactType A₁) (ξ : Module.Dual ℂ D₁.h) (hw : D₁.IsHighestWeight τ ξ) :
    F.FirstHighest τ ((ι₁) ξ) := by
  letI := τ.action
  let f := (pr₁).comp V
  let ρ := P₁.compactTangentEquiv.symm.toLieHom.comp f
  have hρ (H) : ρ (U.tangent H) = ((H₁) H).val := by
    change P₁.compactTangentEquiv.symm (pr₁ (V (U.tangent H))) = _
    rw [hc,P₁.compactTangentEquiv.symm_apply_apply]
  obtain ⟨v,hv,hd,hu⟩ := hw
  refine ⟨v,hv,?_,?_⟩
  · intro H
    rw [hV,hc,L.extendWeight_apply]
    exact hd _
  intro Y hy
  have hp' : ρ Y ∈ positiveRootSubalgebra D₁.h D₁.positiveElement :=
    U.positive_map_of_dominant hD ρ _ (hρ D.positiveElement)
      (fun α ↦ (L.compactRestriction_positive C C₁ α).mp) Y hy
  have he : pr₁ (F.lift Y) = P₁.compactTangentEquiv (ρ Y) := by
    rw [hV]
    exact (P₁.compactTangentEquiv.apply_symm_apply (f Y)).symm
  rw [he]
  exact hu ⟨ρ Y,hp'⟩

/-- The other compact factor contributes zero on the retained axes. -/
theorem exterior_zero
    (hz : ∀ i, pr₂ (F.lift (U.tangent (C.coords.symm (Pi.single (L.index i) 1)))) = 0)
    (i : Fin d) : ζ (C.coords.symm (Pi.single (L.index i) 1)) = 0 := by
  letI := σ.action
  let H := C.coords.symm (Pi.single (L.index i) 1)
  let d₂ := lieAction (B := ℂ ⊗[ℝ] A₂) (Fin σ.dim → ℂ)
  have h : d₂ (pr₂ (F.lift (U.tangent H))) F.v = ζ H • F.v := F.diagonal H
  have h₀ : pr₂ (F.lift (U.tangent H)) = 0 := hz i
  rw [h₀,map_zero] at h
  apply smul_left_injective ℂ F.nonzero
  change ζ H • F.v = (0 : ℂ) • F.v
  rw [zero_smul]
  exact h.symm

end Retains
end ClassicalFPP.SectionEight
