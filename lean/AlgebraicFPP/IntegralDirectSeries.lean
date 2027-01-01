import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralInductionLaws

/-! Descending to the nontrivial orthogonal factor of the indicated size. -/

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
open IntegralDatum SectionSeven OrdinaryGrading OrthogonalAxes LineAxes RowRotation
attribute [local instance 100] LieRing.ofAssociativeRing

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


local notation "ec" => s.basis (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD)
local notation "u" => zeroLength α
local notation "k" => retainedRank β (u) ε δ
local notation "r₀" => u
local notation "t₀" => k
local notation "l₀" => SignatureRealLieAlgebra (Fin ε) (Fin (r₀)) (Fin δ) (Fin (t₀))
local notation "J₀" => OrthogonalCompactIndex (Fin ε) (Fin (r₀)) (Fin δ) (Fin (t₀))

variable {X : HC.{0} ρP.pair} {μ : CompactType A₀}
   {h23 : ABPTV.Theorem23Statement P}

theorem signs_from_direct_source
    (hα : Antitone α) (hβ : Antitone β) (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hdim : 2 * zeroLength β + δ ≤ 2 * zeroLength α + ε)
    (v : FullIndex a b ε δ → ℝ)
    (hb : IntegralPlanes D (ec))
    (H : IntegralSources P hθ D hD s h23 α β X μ v)
    (laws : IntegralInductionTheorems) :
    OrdinarySigns (ec) X μ h23 hβ hdim v := by
  rintro ν hν ⟨I,hI⟩
  obtain ⟨hf,hi,_⟩ := IntegralDatum.integral_size hI (retainedDatum_shape hβ hdim ν)
  letI : Nonempty (J₀) := Fintype.card_pos_iff.mp (lt_trans (by decide : 0 < 2) hi)
  letI : FiniteDimensional ℝ (l₀) :=
    Module.Finite.of_injective (l₀).incl.toLinearMap (fun _ _ h ↦ Subtype.ext h)
  letI : IsKilling ℝ (l₀) :=
    signature_killing_of_card (Fin ε) (Fin (r₀)) (Fin δ) (Fin (t₀)) hi
  letI : IsKilling ℂ (ℂ ⊗[ℝ] l₀) := isKilling_complexification
  have M := match_first_order hα hβ hε hδ hdim ν v hν
  have hs := IntegralCut.supports_left hα hβ hdim
  obtain ⟨A,_,_,_,K₁,hK₁,P₁,R₁,hP₁,hθ₁,D₁,hD₁,Y,τ,p,o,hp₁,hN₁,hpos₁,
    ⟨T₁⟩,hc₁,hY,hmin,hτ,tail,pos,hχ,V,hm,hpair⟩ :=
    H (SectionFive.zeroLength_le α) (retained_le β (zeroLength α) ε δ) hs
  have H₁ := laws.standard hε hδ P₁ hθ₁ D₁ hD₁ K₁ hp₁ hP₁ hc₁ hpos₁ hN₁ ⟨T₁⟩
  let e₁ := o.basis (signatureChosenCompactDualBasis (Fin ε) (Fin (r₀)) (Fin δ) (Fin (t₀))
    P₁ D₁ hθ₁ hD₁)
  exact series_from_parameter (hθ := hθ₁) (X := X) (μ := μ) (h23 := h23) hp₁ hc₁ K₁ hP₁ D₁
    hα hβ hdim ν hf H₁.1 e₁ p tail.to_tailCartan
    Y hY hb pos hN₁ hD₁ T₁ hε hδ
    hχ τ hmin hτ o .direct
    hpos₁ V hm hpair M laws.ordinary H₁.2

#print axioms signs_from_direct_source
end ClassicalFPP.SectionSix
