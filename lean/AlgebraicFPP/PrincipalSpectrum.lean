import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalFullAxes
import AlgebraicFPP.IntegralContents

/-! The absolute parameters of a split group in the full Cartan. -/
noncomputable section
set_option Elab.async false
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 4100
set_option maxHeartbeats 630000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven
open CategoryTheory
attribute [local instance 100] LieRing.ofAssociativeRing
section

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))) [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)


variable [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  {V : Type} [AddCommGroup V] [Module ℂ V] {c : ℕ}
local notation "𝔤" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)

/-- The absolute values of the real infinitesimal character, enumerated
on the full fundamental Cartan. The ordering of split axes is still free. -/
def PrincipalSpectrum (π : (𝔤) →ₗ⁅ℂ⁆ Module.End ℂ V) (x : Fin c → ℝ) : Prop :=
  ∃ (B : Type) (_ : CommRing B) (_ : HopfAlgebra ℂ B)
      (Q : ProperThetaStableParabolic P B) (C : BottomLayerCartan D Q)
      (T : PositiveCartan (𝔤)) (ξ : Module.Dual ℂ T.h),
    ξ ∈ T.rootSystem.rootSpan ℝ ∧ HasInfinitesimalCharacter π (T.centralCharacter ξ) ∧
    ∃ j : Fin c ≃ FullIndex a b ε δ, ∀ i, ∃ H : T.h,
      H.val = (signatureOriginalFullCartanBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
        P hθ D Q C hD (j i)).val ∧ |(ξ H).re| = x i

end

variable {a b ε δ : ℕ}
theorem full_abs_repr {H : Type} [AddCommGroup H] [Module ℂ H]
    (v : Basis (FullIndex a b ε δ) ℂ H)
    (s : PlaneSigns a b ε δ) (χ : Module.Dual ℂ H) (i : FullIndex a b ε δ) :
    |((s.fullBasis v.dualBasis).repr χ i).re| = |(χ (v i)).re| := by
  rw [s.full_repr,Basis.dualBasis_repr]
  rcases i with (i|i)|i
  · simp only [PlaneSigns.fullUnits,PlaneSigns.units,Sum.elim_inl,RowSigns.inverse_apply]
    split <;> simp
  · simp only [PlaneSigns.fullUnits,PlaneSigns.units,Sum.elim_inl,Sum.elim_inr,RowSigns.inverse_apply]
    split <;> simp
  · simp [PlaneSigns.fullUnits]

#print axioms full_abs_repr
end ClassicalFPP.SectionSeven
