import SharedGK.Modules.Basic
import AlgebraicFPP.OrthogonalIntervalParabolic
import AlgebraicFPP.PlaneCutSupport

/-! The intermediate parabolic retaining the planes of the mixed row. -/
noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2250000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open CompactFactor
attribute [local instance 100] LieRing.ofAssociativeRing

variable {a b : ℕ}
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 1) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 1) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 1) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 1) (Fin b))) [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin 0) (Fin a) (Fin 1) (Fin b))
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan (Fin 0) (Fin a) (Fin 1) (Fin b) P)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin 0) (Fin a) (Fin 1) (Fin b)
  P D hθ hD
local notation "coords" => signatureChosenCompactCartanEquiv (Fin 0) (Fin a) (Fin 1) (Fin b)
  P D hθ hD
local notation "𝔤" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin 0) (Fin a) (Fin 1) (Fin b)

variable (s : PlaneSigns a b 0 1)
local notation "e₀" => s.basis (basis₀)

local notation "Ix" => Fin a ⊕ Fin b
open SectionFour SectionSeven
variable {α : Weight a} {β : Weight b} {X : HC.{0} ρP.pair}
  (I : ABPTV.BottomLayerInput C X)
local notation "ct" => fun i : Fin a ⊕ Fin b ↦ SectionSeven.contents α β 0 1 (.inl i)

theorem signature_cut_parabolic (R : Cut α β)
    (hp : ∀ i, 0 < SectionSeven.contents α β 0 1 i) (hne : R.Proper)
    (hg : ∀ i, ((e₀) i C.compactGrading).re = (ct) i) :
    ∃ (y : C.Weight) (hy : C.Dominant (fun _ ↦ True) y) (hny : y ≠ 0),
      (C.atWeight y hy hny).ContainsLambdaAParabolic I.lambdaA ∧
      (∀ i, (e₀) (.inl i) (C.atWeight y hy hny).compactGrading = 0 ↔
        a - rank α β ≤ i.val) ∧
      (∀ i, (e₀) (.inr i) (C.atWeight y hy hny).compactGrading = 0 ↔
        b - zeroLength β ≤ i.val) := by
  have hne₁ : ∃ i, Cut.collapse α β ((e₀) i C.compactGrading).re ≠ 0 := by
    simp only [hg]
    exact R.collapse_ne hp hne
  obtain ⟨y,hy,hny,he,hs⟩ := signature_coarsening P hθ D Q C hD s
    (by decide) (by decide) (Cut.collapse α β) Cut.collapse_mono Cut.collapse_neg
    hne₁
  let T := C.atWeight y hy hny
  have hz (j : Fin a ⊕ Fin b) :
      (e₀) j T.compactGrading = 0 ↔ Cut.collapse α β ((ct) j) = 0 := by
    have h : ((e₀) j T.compactGrading).re = Cut.collapse α β ((ct) j) := by
      rw [← hg]
      exact he j
    exact ⟨fun e ↦ by rw [← h,e]; rfl, fun e ↦ Complex.ext (h.trans e)
      (signature_oriented_grading_real P hθ D _ T hD s j)⟩
  refine ⟨y,hy,hny,C.atWeight_contains_of_sign I.lambdaA y hy hny ?_,
    fun j ↦ (hz _).trans (R.collapse_left j),fun j ↦ (hz _).trans (R.collapse_right hp j)⟩
  intro x hx
  have ht : 0 ≤ (C.root x C.compactGrading).re := by
    change 0 ≤ (x.1 (C.includeCompact C.compactGrading)).re
    rw [C.grading_eq]
    exact I.contains x hx
  have hu := hs x ht
  change 0 ≤ (x.1 (C.includeCompact (C.projectedParameterCompactGrading y))).re at hu
  rwa [C.projectedParameterCompactGrading_root,Complex.ofReal_re] at hu

#print axioms signature_cut_parabolic
end ClassicalFPP.SectionSix
