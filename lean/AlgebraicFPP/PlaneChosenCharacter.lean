import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneFullParameter
import AlgebraicFPP.PlaneChosenFactor
import AlgebraicFPP.PlaneTailAxes
import AlgebraicFPP.PlaneFactorAxis
import AlgebraicFPP.OrthogonalAxisInclusion
import AlgebraicFPP.OrientedFullCartan

/-! The signed parameter of the selected factor at the cut. -/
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


open CategoryTheory
theorem ChosenSpinFactor.parameter
    {α : Weight a} {β : Weight b} (s : PlaneSigns a b ε δ) (ξ : Dual ℂ Q.C.h)
    {γ : PairConjugation P₁.pairCoordinates} {J : Representations.{0} P₁.pairCoordinates}
    (sel : ChosenSpinFactor P Q hr ht α β s (ξ - Q.rhoU) γ J) :
    ∃ η : Dual ℂ Q₁.C.h,
      HasInfinitesimalCharacter J.action (Q₁.C.centralCharacter η) ∧
      ∀ i : Fin r ⊕ Fin t,
        ((s.tail hr ht).fullBasis (c₁)).repr η (.inl i) =
          (s.fullBasis (c₀)).repr ξ (.inl (tailSlots hr ht i)) := by
  cases sel with
  | of_selected hθ' D' C' hD' I h23 hw hv M hW e hL hM =>
    have hZ := C'.selected_fine_character I h23
    rw [hv] at hZ
    obtain ⟨T,⟨F⟩⟩ := CartanFactor.exists_first (Q := Q) M.map.lie
    have hχ := M.first_character hW.1 (F.character _ _ hZ)
    obtain ⟨η,he,hp⟩ := tail_full_parameter P hr ht P₁ hθ D hD hθ₁ D₁ hD₁ C Q₁ C₁
      e M.map.lie hL hM F s ξ
    refine ⟨η,?_,hp⟩
    rw [he]
    exact hχ

#print axioms ChosenSpinFactor.parameter
end ClassicalFPP.SectionSix
