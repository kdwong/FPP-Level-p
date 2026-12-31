import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneEqualCartan
import AlgebraicFPP.PlaneTailAxes
import AlgebraicFPP.PlaneFactorAxis
import AlgebraicFPP.OrthogonalAxisInclusion
import AlgebraicFPP.OrientedFullCartan

/-! Normalized parameters in the signed basis of the retained factor. -/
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
  [IsEmpty (Fin ε × Fin δ)]

local notation "v₁" => signatureOriginalFullCartanBasis (Fin ε) (Fin r) (Fin δ) (Fin t)
  P₁ hθ₁ D₁ Q₁ C₁ hD₁
local notation "c₁" => signatureOriginalFullCartanDualBasis (Fin ε) (Fin r) (Fin δ) (Fin t)
  P₁ hθ₁ D₁ Q₁ C₁ hD₁

theorem tail_full_parameter
  (e : (ℂ ⊗[ℝ] l₀) ≃ₗ⁅ℂ⁆ (U))
  (L : ((ℂ ⊗[ℝ] l₀) × (L₂)) ≃ₗ⁅ℂ⁆ Q.l)
  (hL : ∀ x y, (L (x,y)).val = (e x).val + y.val)
  (hM : ∀ x, ((φ) (e x).val).val.submatrix (j₀) (j₀) = ((ψ) x).val)
  {T : PositiveCartan (ℂ ⊗[ℝ] l₀)} (F : CartanFactor Q T L)
  (s : PlaneSigns a b ε δ) (ξ : Dual ℂ Q.C.h) :
    ∃ η : Dual ℂ Q₁.C.h,
      Q₁.C.centralCharacter η = T.centralCharacter ((show Module.Dual ℂ Q.C.h from ξ - Q.rhoU).comp F.inclusion.toLinearMap) ∧
      ∀ i : Fin r ⊕ Fin t,
        ((s.tail hr ht).fullBasis (c₁)).repr η (.inl i) =
          (s.fullBasis (c₀)).repr ξ (.inl (tailSlots hr ht i)) := by
  let u : ((Fin r ⊕ Fin t) ⊕ (Fin ε × Fin δ)) → ℂ :=
    Sum.elim (fun i ↦ ξ ((v₀) (.inl (tailSlots hr ht i)))) (fun _ ↦ 0)
  have haxes : ∀ i, ∃ H : T.h, H.val = ((v₁) i).val ∧
      ((show Module.Dual ℂ Q.C.h from ξ - Q.rhoU).comp F.inclusion.toLinearMap) H = u i := by
    rintro (i|j)
    · obtain ⟨H,he,hH⟩ := tail_cartan_axis P hr ht P₁ hθ D hD hθ₁ D₁ hD₁ C e L hL hM F i
      refine ⟨H,he.trans (signature_full_axis_compact (Fin ε) (Fin r) (Fin δ) (Fin t)
        P₁ hθ₁ D₁ Q₁ C₁ hD₁ i).symm,?_⟩
      rw [F.unshifted_parameter]
      exact congrArg ξ hH
    · exact isEmptyElim j
  obtain ⟨η,hχ,hu⟩ := Q₁.C.exists_parameter_of_axes T (v₁) _ u haxes
  refine ⟨η,hχ,fun i ↦ ?_⟩
  have he : (s.tail hr ht).fullUnits (.inl i : (Fin r ⊕ Fin t) ⊕ (Fin ε × Fin δ)) =
      s.fullUnits (.inl (tailSlots hr ht i) : (Fin a ⊕ Fin b) ⊕ (Fin ε × Fin δ)) := by cases i <;> rfl
  rw [PlaneSigns.full_repr,PlaneSigns.full_repr,he]
  simp only [signatureOriginalFullCartanDualBasis,Basis.dualBasis_repr]
  rw [hu]; rfl

#print axioms tail_full_parameter
end ClassicalFPP.SectionSix
