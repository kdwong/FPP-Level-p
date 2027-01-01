import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralProjectionSigns
import AlgebraicFPP.IntegralCutGrading
import AlgebraicFPP.IntegralCutSupport
import AlgebraicFPP.SignatureProjectionSupport

/-! Restriction of the chosen weight and the fine representative at the integral cut. -/
set_option Elab.async false
noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 500000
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
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "basis₁" => signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P hθ D Q C hD

open ClassicalFPP.SectionThree

local notation "B₀" => Basis.ofEquivFun
  (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD)

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  (hε : ε ≤ 1) (hδ : δ ≤ 1)
  (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
  {X : HC.{0} ρP.pair} {μ : CompactType A₀}
  (hX : (ABPTV.inCoordinates ρP X).IsIrreducible) (hlow : D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ)


open SectionSeven CompactFactor SectionFour
variable (s : PlaneSigns a b ε δ) {α : Weight a} {β : Weight b}
local notation "e₀" => s.basis (basis₀)
local notation "e₁" => s.fullBasis (basis₁)
local notation "T₀" => ABPTV.theorem23 P


variable {ψ : Dual ℂ Q.C.h} {r t : ℕ} {h23 : ABPTV.Theorem23Statement P}
open IntegralCut

private theorem zero_of_flip {a b : ℕ} (z : ℂ) (hz : z.im = 0) (v : ℂˣ)
    (f : Fin a ⊕ Fin b → Bool) (x : Fin a ⊕ Fin b → ℝ) (i : Fin a ⊕ Fin b)
    (h : z.re = flipBy f x i) : v • z = 0 ↔ x i = 0 := by
  rw [Units.smul_def,smul_eq_mul,mul_eq_zero,or_iff_right (Units.ne_zero _),
    Complex.ext_iff,Complex.zero_re,Complex.zero_im,hz,eq_self,and_true,h,flipBy]
  split <;> simp

theorem vanishing_of_signed_grade (x : Fin a ⊕ Fin b → ℝ)
    (h : ∀ i, ((e₀) i C.compactGrading).re = x i) (i : Fin a ⊕ Fin b) :
    (e₀) i C.compactGrading = 0 ↔ x i = 0 := by
  have hi : ((basis₀) i C.compactGrading).im = 0 := by
    rw [signatureChosenCompactDualBasis_apply]
    exact compact_grading_real (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD Q C i
  exact (congrArg (fun z : ℂ ↦ z = 0) (s.apply (basis₀) i C.compactGrading)).to_iff.trans
    (zero_of_flip _ hi _ s.flip x i (s.grading (basis₀) C.compactGrading x h i))

include hε hδ in
theorem integral_projection_at_tail (supp : Supports α β ε δ r t) (hp : r < a ∨ t < b)
    (sel : C.SelectedAtProjection X h23 μ (integralRows (e₀) α β)
      (integralContentWeight (e₀) α β ε δ) ψ) :
    ∃ (y : C.Weight) (hy : C.Dominant (fun _ ↦ True) y) (hny : y ≠ 0)
        (I : ABPTV.BottomLayerInput (C.atWeight y hy hny) X),
      I.lowestType = μ ∧ I.weight = integralRows (e₀) α β ∧
      I.lambdaA = integralContentWeight (e₀) α β ε δ ∧
      (C.atWeight y hy hny).fineParameter I h23 = ψ ∧
      (∀ i, (e₀) (.inl i) (C.atWeight y hy hny).compactGrading = 0 ↔ a - r ≤ i.val) ∧
      (∀ i, (e₀) (.inr i) (C.atWeight y hy hny).compactGrading = 0 ↔ b - t ≤ i.val) := by
  exact (supp.proper hp).elim fun u hu ↦
    (projected_at_cut P hθ D Q C hD s hε hδ (integralRows (e₀) α β) (values α β ε δ)
      u hu.1 hu.2.1 hu.2.2.1 sel).elim fun y h ↦ h.elim fun hd h ↦ h.elim fun hny h ↦
      h.elim fun I hv ↦ by
        have hz := vanishing_of_signed_grade P hθ D _ (C.atWeight y hd hny) hD s
          (fun i ↦ u (values α β ε δ i)) hv.2.2.2.2
        exact ⟨y,hd,hny,I,hv.1,hv.2.1,hv.2.2.1,hv.2.2.2.1,
          fun i ↦ (hz (.inl i)).trans (hu.2.2.2.1 i),
          fun i ↦ (hz (.inr i)).trans (hu.2.2.2.2 i)⟩

#print axioms integral_projection_at_tail
end ClassicalFPP.SectionSix
