import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalSpectrum
import AlgebraicFPP.PrincipalFactorAxis
import AlgebraicFPP.SignatureTailCharacter
import AlgebraicFPP.PrincipalZeroOrder

/-! The infinitesimal character of the orthogonal factor in arbitrary direct product coordinates. -/
set_option Elab.async false
noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open CompactFactor TauCeti.Comodule Langlands.LinearAlgebraicGroups
attribute [local instance 100] LieRing.ofAssociativeRing

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
local notation "φ" => signaturePairedComplexificationEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)

variable {r t : ℕ} (hr : r ≤ a) (ht : t ≤ b)
  {A₁ : Type} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t))]
  (P₁ : CartanPair A₁ (SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t)))
open SectionSeven
local notation "ψ" => signaturePairedComplexificationEquiv (Fin ε) (Fin r) (Fin δ) (Fin t)
local notation "j₀" => tailAxes (ε := ε) (δ := δ) hr ht
open SectionEight
variable [P.pairCoordinates.Presentation] [P₁.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)
  (hθ₁ : P₁.theta = signatureRealCartan (Fin ε) (Fin r) (Fin δ) (Fin t))
  (D₁ : CompactWeightData P₁)
  (hD₁ : D₁.h = signatureStandardCompactCartan (Fin ε) (Fin r) (Fin δ) (Fin t) P₁)

local notation "q₀" => signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD
local notation "b₀" => Basis.ofEquivFun (q₀)
variable {B : Type} [CommRing B] [HopfAlgebra ℂ B] {Q : ProperThetaStableParabolic P B}
  [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
local notation "l₀" => SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t)
local notation "X₀" => Q.grading.val
local notation "S₀" => Set.range (j₀)
local notation "U" => block (φ) (S₀) (X₀)
local notation "L₂" => block (φ) (S₀)ᶜ (X₀)

local notation "b₁" => Basis.ofEquivFun
  (signatureChosenCompactCartanEquiv (Fin ε) (Fin r) (Fin δ) (Fin t) P₁ D₁ hθ₁ hD₁)
local notation "v₀" => signatureOriginalFullCartanBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P hθ D Q C hD
local notation "c₀" => signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P hθ D Q C hD

variable {B₁ : Type} [CommRing B₁] [HopfAlgebra ℂ B₁]
  (Q₁ : ProperThetaStableParabolic P₁ B₁)
  (C₁ : BottomLayerCartan D₁ Q₁)


local notation "v₁" => signatureOriginalFullCartanBasis (Fin ε) (Fin r) (Fin δ) (Fin t)
  P₁ hθ₁ D₁ Q₁ C₁ hD₁
local notation "c₁" => signatureOriginalFullCartanDualBasis (Fin ε) (Fin r) (Fin δ) (Fin t)
  P₁ hθ₁ D₁ Q₁ C₁ hD₁



open SectionSeven
variable {V : Type} [AddCommGroup V] [Module ℂ V] [IsKilling ℝ
    (SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t))]
local notation "w₀" j:arg => Sum.map (tailSlots hr ht) id j

include C₁ in
theorem principal_tail_spectrum
  (e : (ℂ ⊗[ℝ] l₀) ≃ₗ⁅ℂ⁆ (U))
  (L : ((ℂ ⊗[ℝ] l₀) × (L₂)) ≃ₗ⁅ℂ⁆ Q.l)
  (hL : ∀ x y, (L (x,y)).val = (e x).val + y.val)
  (hM : ∀ x, ((φ) (e x).val).val.submatrix (j₀) (j₀) = ((ψ) x).val)
  {π : (ℂ ⊗[ℝ] l₀) →ₗ⁅ℂ⁆ Module.End ℂ V}
  {ξ : Dual ℂ Q.C.h} (hc : HasTailCharacter P Q hr ht ξ π)
  (hreal : ξ ∈ Q.C.rootSystem.rootSpan ℝ) (s : PlaneSigns a b ε δ)
  {c : ℕ} (x : Fin c → ℝ) (j : Fin c ≃ FullIndex r t ε δ)
  (hj : ∀ i, |((s.fullBasis (c₀)).repr (ξ + Q.rhoU) (w₀ (j i))).re| = x i) :
    PrincipalSpectrum P₁ hθ₁ D₁ hD₁ π x := by
  obtain ⟨S,_,_,E,T,F,hE,hχ⟩ := hc
  refine ⟨B₁,_,_,Q₁,C₁,T,_,F.real_restriction hreal,hχ,j,fun i ↦ ?_⟩
  have ht' := signature_full_tail P hr ht P₁ hθ D hD hθ₁ D₁ hD₁ C Q₁ C₁ (j i)
  obtain ⟨H,hH,hi⟩ := principal_factor_axis P hr ht e L hL hM F hE
    ((v₀) (w₀ (j i))) ((v₁) (j i)).val ht'.1 ht'.2
  refine ⟨H,hH,?_⟩
  have he := full_abs_repr (v₀) s (ξ + Q.rhoU) (w₀ (j i))
  rw [← hi,LinearMap.add_apply,F.rhoU_zero,add_zero] at he
  exact he.symm.trans (hj i)

#print axioms principal_tail_spectrum
end ClassicalFPP.SectionSix
