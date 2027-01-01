import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralProjectionSigns
import AlgebraicFPP.IntegralCutGrading
import AlgebraicFPP.IntegralCutSupport
import AlgebraicFPP.IntegralSourceAtZero
import AlgebraicFPP.IntegralSourceOnLevi

/-! Restriction of the chosen weight and the fine representative at the integral cut. -/
set_option Elab.async false
noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 780000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))) [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]

open SectionSeven CompactFactor SectionFour
variable (s : PlaneSigns a b ε δ) {α : Weight a} {β : Weight b}

/-- The relevant Levi summand is required only when its real orthogonal
dimension exceeds two, as is forced by any admissible moving set. -/
def IntegralSources (h23 : ABPTV.Theorem23Statement P) (α : Weight a) (β : Weight b)
    (X : HC.{0} ρP.pair) (μ : CompactType A₀) (v : FullIndex a b ε δ → ℝ) : Prop :=
  ∀ {r t : ℕ} (hr : r ≤ a) (ht : t ≤ b)
    [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t))]
    [IsKilling ℝ (SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t))]
    [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t))]
    [Nonempty (OrthogonalCompactIndex (Fin ε) (Fin r) (Fin δ) (Fin t))],
    IntegralCut.Supports α β ε δ r t → IntegralTailSource P hθ D hD hr ht s h23 α β X μ v

variable {h23 : ABPTV.Theorem23Statement P} {X : HC.{0} ρP.pair} {μ : CompactType A₀}

theorem integral_sources_whole (v : FullIndex a b ε δ → ℝ)
    (h : ∀ [IsKilling ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))],
      IntegralTailSource P hθ D hD (le_refl a) (le_refl b) s h23 α β X μ v)
    (hz : ∀ i, integralContents α β ε δ i = 0) :
    IntegralSources P hθ D hD s h23 α β X μ v := by
  intro r t hr ht _ _ _ _ supp
  have hh : ¬ (r < a ∨ t < b) := fun h ↦ supp.nonzero h hz
  have ha : r = a := by omega
  have hb : t = b := by omega
  subst r t
  exact @h inferInstance

#print axioms integral_sources_whole
end ClassicalFPP.SectionSix
