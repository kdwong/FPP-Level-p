import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionSevenRetainedPosition
import ClassicalFPP.SectionSevenRealization

/-! Lemma 7.3. The selected even coordinate of the residual highest
weight increases by one. The odd spin weight and the exterior
representation are unchanged. -/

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

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} [ρP : P.pairCoordinates.Presentation] {D₁ : CompactWeightData P}
  {f : Basis (Fin (rank α β) ⊕ Fin (zeroLength β)) ℂ (Dual ℂ D₁.h)}
  {p : D.h →ₗ[ℂ] D₁.h}

/-- On the residual even row the highest weight is
$(l_1-1/2,\ldots,l_r-1/2)$. -/
abbrev Cut.initial (C : Cut α β)
    (f : Basis (Fin (rank α β) ⊕ Fin (zeroLength β)) ℂ (Dual ℂ D₁.h)) :=
  spinRows f (tailWeight α C.size) 0

/-- Highest weight of the proposed constituent on the residual factor. -/
abbrev Cut.raised (C : Cut α β)
    (f : Basis (Fin (rank α β) ⊕ Fin (zeroLength β)) ℂ (Dual ℂ D₁.h))
    (j : Fin (rank α β)) :=
  shiftedRows f (minusculeShift (tailWeight α C.size) (.inl j)) (fun _ ↦ 0)

/-- Restriction to the last $r$ and $s$ coordinates identifies the
change of the two residual highest weights with the ambient change. -/
theorem TailProjection.plane_shift
    (π : TailProjection e f p C.size (SectionFive.zeroLength_le β))
    (j : Fin (rank α β)) :
    (C.raised f j - C.initial f).comp p =
    shiftedRows e (minusculeShift α (.inl (tailIndex C.size j)))
      (fun k ↦ (β k : ℤ)) - spinRows e α β :=
  π.shift α β (tailWeight α C.size) 0
    (.inr (.inl j) : CompactRowIndex (Fin 0) (Fin (rank α β)))
    (.inl 0 : CompactRowIndex (Fin 1) (Fin (zeroLength β)))

variable {γ : PairConjugation P.pairCoordinates} {J : Representations.{0} P.pairCoordinates}
  {U τ : CompactType A}

/-- A single product decomposition at the initial parameter suffices
for every occurring detecting type. No splitting of the central
cover of the Levi is required. -/
theorem CoveredFactor.plane_position
    (L : CoveredFactor D X μ (spinRows e α β) h23 D₁ p (C.initial f) γ J)
    (π : TailProjection e f p C.size (SectionFive.zeroLength_le β))
    (k : CompactRealization γ) (h₀ : U.Occurs J.coaction)
    (hU : D₁.IsHighestWeight U (C.initial f))
    (hτ : D₁.IsHighestWeight τ (C.raised f j)) (occ : τ.Occurs J.coaction) :
    SpinPosition D X μ (spinRows e α β)
      (shiftedRows e (minusculeShift α (.inl (tailIndex C.size j)))
        (fun i ↦ (β i : ℤ)) - spinRows e α β) h23 γ J U τ := by
  rw [← π.plane_shift (C := C) j]
  exact L.position k h₀ hU occ hτ

end ClassicalFPP.SectionSeven
