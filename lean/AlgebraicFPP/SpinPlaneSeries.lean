import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.SpinPlanePosition
import ClassicalFPP.SectionSevenWholePosition

/-! The two realizations in the exceptional part of Section 7.
At the origin the selected constituent is either the original
representation or a factor of the inducing representation on a cover.
The occurrence of the raised type in that constituent is a conclusion
of the deformation argument. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFive (minusculeShift CompactRealization)
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionSeven

variable {a b : ℕ} {α : Weight a} {β : Weight b}
  {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀] [LieAlgebra ℝ g₀]
  [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  {P₀ : CartanPair A₀ g₀} [ρP₀ : P₀.pairCoordinates.Presentation] {D : CompactWeightData P₀} {X : HC.{0} ρP₀.pair}
  {e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h)} {μ : CompactType A₀}
  {h23 : ABPTV.Theorem23Statement P₀} {C : Cut α β} {j : Fin (rank α β)}

variable {y : Fin (rank α β) → ℝ} {h : ℝ}

/-- The compact restriction of the standard family and the normalized
operators at the proposed highest weight. -/
structure PlaneFamily {A g K : Type} [CommRing A] [HopfAlgebra ℝ A]
    [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
    [IsKilling ℂ (ℂ ⊗[ℝ] g)] [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [T2Space K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (C : Cut α β) (y : Fin (rank α β) → ℝ) (h : ℝ) (j : Fin (rank α β))
    (P : CartanPair A g) [ρP : P.pairCoordinates.Presentation] (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
    (S J : Ray → Representations.{0} P.pairCoordinates) (U τ : CompactType A) where
  family : Family P κ S J U
  inner : Inner P
  test : PlaneTest C.degree (moving C.degree y h) j (restriction family.action)
    (typeAt κ U) (typeAt κ τ)
  operators : Intertwiners y (moving C.degree y h) (typeAt κ τ)
    (fun t ↦ compactAt κ (J t)) (PlaneFactor C.degree y h j) (Inversion C.degree y h j)

/-- The Cartan coordinates of the inducing representations are specified
before any occurrence in the irreducible quotient is known. -/
inductive PlaneSeries (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h))
    (X : HC.{0} ρP₀.pair) (μ : CompactType A₀) (h23 : ABPTV.Theorem23Statement P₀)
    (C : Cut α β) (y : Fin (rank α β) → ℝ) (h : ℝ) (j : Fin (rank α β)) : Prop where
  | whole {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
      [T2Space K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
      {S J : Ray → Representations.{0} P₀.pairCoordinates}
      {κ : K →* WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ)} {τ : CompactType A₀}
      (F : PlaneFamily C y h j P₀ κ S J μ τ)
      (ident : (J origin).V ≃ₗ[ℂ] X.obj.V)
      (intertwines : (J origin).Intertwines (ABPTV.inCoordinates ρP₀ X) ident.toLinearMap)
      (weight : D.IsHighestWeight τ (shiftedRows e
        (minusculeShift α (.inl (tailIndex C.size j))) (fun i ↦ (β i : ℤ))))
  | proper {A g K : Type} [CommRing A] [HopfAlgebra ℝ A]
      [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
      [IsKilling ℂ (ℂ ⊗[ℝ] g)] [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
      [T2Space K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
      {P : CartanPair A g} [ρP : P.pairCoordinates.Presentation] {S J : Ray → Representations.{0} P.pairCoordinates}
      {κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)} {U τ : CompactType A}
      (F : PlaneFamily C y h j P κ S J U τ)
      {D₁ : CompactWeightData P}
      {f : Basis (Fin (rank α β) ⊕ Fin (zeroLength β)) ℂ (Dual ℂ D₁.h)}
      {p : D.h →ₗ[ℂ] D₁.h}
      (tail : TailProjection e f p C.size (SectionFive.zeroLength_le β))
      (base : D₁.IsHighestWeight U (C.initial f))
      (weight : D₁.IsHighestWeight τ (C.raised f j))
      (factor : CoveredFactor D X μ (spinRows e α β) h23 D₁ p (C.initial f)
        (P.pairCoordinatesConjugation F.family.real) (J origin))

variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {Q : ProperThetaStableParabolic P₀ B} [Q.ambientPair.Presentation] (T : BottomLayerCartan D Q)

include T in
theorem PlaneSeries.realization (L : PlaneSeries e X μ h23 C y h j) :
    PlaneRealization e X μ h23 C y h j := by
  cases L with
  | whole F ident intertwines weight =>
    refine .mk _ _ _ _ _ _ F.family F.inner F.test F.operators (fun _ ↦ .ordinary ?_)
    have sep : SeparatingPointFamily fun p : A₀ →ₐ[ℝ] ℝ ↦ complexPoint A₀ p := by
      intro r s he
      apply F.family.separates
      intro k
      obtain ⟨q,hq⟩ := F.family.points k
      dsimp only
      rw [hq]
      exact he q
    apply whole_position T F.family.real sep ident intertwines
    rwa [show spinRows e α β + (shiftedRows e (minusculeShift α (.inl (tailIndex C.size j)))
        (fun i ↦ (β i : ℤ)) - spinRows e α β) = shiftedRows e
        (minusculeShift α (.inl (tailIndex C.size j))) (fun i ↦ (β i : ℤ)) by abel]
  | proper F tail base weight factor =>
    exact .mk _ _ _ _ _ _ F.family F.inner F.test F.operators
      (factor.plane_position tail F.family.realization (F.family.lowest origin) base weight)

end ClassicalFPP.SectionSeven
