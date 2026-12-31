import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneTailAxes
import AlgebraicFPP.PrincipalRigidIdeal
import AlgebraicFPP.PlaneFactorAxis
import AlgebraicFPP.OrthogonalAxisInclusion
import AlgebraicFPP.OrientedFullCartan

/-! The parameter on any realization of the prescribed orthogonal ideal. -/
noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option Elab.async false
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

theorem principal_factor_axis
  (e : (ℂ ⊗[ℝ] l₀) ≃ₗ⁅ℂ⁆ (U))
  (L : ((ℂ ⊗[ℝ] l₀) × (L₂)) ≃ₗ⁅ℂ⁆ Q.l)
  (hL : ∀ x y, (L (x,y)).val = (e x).val + y.val)
  (hM : ∀ x, ((φ) (e x).val).val.submatrix (j₀) (j₀) = ((ψ) x).val)
  {S : Type} [LieRing S] [LieAlgebra ℂ S]
  {E : ((ℂ ⊗[ℝ] l₀) × S) ≃ₗ⁅ℂ⁆ Q.l}
  {T : PositiveCartan (ℂ ⊗[ℝ] l₀)} (F : CartanFactor Q T E)
  (hE : ∀ x, ((φ) (E (x,0)).val).val.submatrix (j₀) (j₀) = ((ψ) x).val)
  (X : Q.C.h) (Y : ℂ ⊗[ℝ] l₀) (hX : Supported (S₀) ((φ) X.val).val)
  (hY : ((φ) X.val).val.submatrix (j₀) (j₀) = ((ψ) Y).val) :
    ∃ H : T.h, H.val = Y ∧ F.inclusion H = X := by
  have h₁ (z : Q.l) : ((ψ) (L.symm z).1).val = ((φ) z.val).val.submatrix (j₀) (j₀) :=
    (hM _).symm.trans (first_submatrix (φ) (X₀) (j₀) e L hL z)
  have h₂ : ∀ x, E (x,0) = L (x,0) := by
    refine first_summand_fixed E L ?_
    intro x
    apply (ψ).injective
    exact Subtype.ext ((h₁ (E (x,0))).trans (hE x))
  let z := LieSubalgebra.inclusion Q.cartan_le_levi X
  have he : E.symm z = (Y,0) := by
    refine (congrArg E.symm ?_).trans (E.symm_apply_apply (Y,0))
    rw [h₂]
    refine (L.apply_symm_apply z).symm.trans (congrArg L ?_)
    refine Prod.ext ((ψ).injective ?_) (second_zero_of_supported (φ) (X₀) (j₀) e L hL z hX)
    exact Subtype.ext ((h₁ z).trans hY)
  refine ⟨F.projection X,?_,F.retract_first X (congrArg Prod.snd he)⟩
  exact (F.project_eq X).trans (congrArg Prod.fst he)

#print axioms principal_factor_axis
end ClassicalFPP.SectionSix
