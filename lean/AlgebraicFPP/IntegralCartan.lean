import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.IntegralExchange
import AlgebraicFPP.OrientedBottom
import AlgebraicFPP.OrthogonalHermitianZero
import AlgebraicFPP.OrientedFullCartan

/-! Orthogonal Cartan coordinates for a specified pair of integral
rows. Only the coordinates change when the two rows are interchanged.
The group, the parabolic and the module remain the same. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 540000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionSix
open SectionThree IntegralDatum

variable {a b ε δ : ℕ} {A₀ g₀ B : Type}
  [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀] [LieAlgebra ℝ g₀]
  [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation] {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {C : BottomLayerCartan D Q}
  {e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h)}
  {f : Basis (FullIndex a b ε δ) ℂ (Dual ℂ Q.C.h)}
  {α : Weight a} {β : Weight b} {X : HC.{0} ρP.pair} {μ : CompactType A₀}

local notation "Idx" => FullIndex a b ε δ

def integralContentWeight (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h))
    (α : Weight a) (β : Weight b) (ε δ : ℕ) : Dual ℂ D.h :=
  realCoordinateWeightMap e (Sum.elim (rowContent α β ε δ 0) (rowContent β α δ ε 0))

omit [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] in
theorem swap_integralContentWeight :
    integralContentWeight (swapRows e) β α δ ε = integralContentWeight e α β ε δ :=
  swapRows_weight e _ _

/-- The compact and full Cartan coordinates, including the
projection of the shifted compact weight and the full root system.
For odd–odd signature every Weyl orbit invariant under the
Cartan involution lies on the union of the coordinate hyperplanes. -/
structure IntegralCartan (C : BottomLayerCartan D Q)
    (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h))
    (f : Basis (FullIndex a b ε δ) ℂ (Dual ℂ Q.C.h))
    (α : Weight a) (β : Weight b) : Prop where
  real : RealRows e
  rule : OrthogonalVectorRule e ε δ
  roots : Set.range Q.C.rootSystem.root =
    compactRowCoordinateRoots (Fin ((ε + δ) % 2)) f
  projection : C.Dominant (fun _ ↦ True) (integralRows e α β + (2 : ℂ) • D.rho) →
    C.IsLambdaA (integralRows e α β) (integralContentWeight e α β ε δ)
  sign : (∀ i, (f i Q.grading).re = integralContents α β ε δ i) →
    ∀ x : Q.C.h.root, 0 ≤ D.weightForm (integralContentWeight e α β ε δ) (C.root x) →
      0 ≤ (x.val Q.grading).re
  cut : ∀ t : ℝ, 0 < t →
    ∃ H : Q.C.h, (∃ T : P.kReal, (H : ℂ ⊗[ℝ] g₀) = Complex.I ⊗ₜ[ℝ] (T : g₀)) ∧
      ∀ i, f i H = if t ≤ integralContents α β ε δ i then 1 else 0
  stable : P.StableCartan Q.C
  odd : ε = 1 → δ = 1 →
    ∀ x : Dual ℂ Q.C.h, Q.C.centralCharacter (x.comp C.thetaCartan) =
      Q.C.centralCharacter x → ∃ i, f.repr x i = 0

namespace IntegralCartan

variable (F : IntegralCartan C e f α β)

include F in
theorem swap : IntegralCartan C (swapRows e) (swapFull f) β α := by
  refine ⟨RealRows.swap (e := e) F.real,OrthogonalVectorRule.swap F.rule,F.roots.trans (swapFull_roots f).symm,?_,?_,?_,F.stable,?_⟩
  · rw [swap_integralRows,swap_integralContentWeight]
    exact F.projection
  · intro hg
    rw [swap_integralContentWeight]
    apply F.sign
    intro i
    have h := hg (swapIndex a b ε δ i)
    rw [swapFull,Basis.reindex_apply,Equiv.symm_apply_apply] at h
    rcases i with (i|j)|z <;> exact h
  · intro t ht
    obtain ⟨H,hH,h⟩ := F.cut t ht
    refine ⟨H,hH,fun i ↦ ?_⟩
    rw [swapFull,Basis.reindex_apply,h]
    rcases i with (i|j)|z <;> rfl
  intro hδ hε x hx
  exact swapFull_zero f x (F.odd hε hδ x hx)

/-- The actual bottom-layer input on ordered rows. -/
def input (F : IntegralCartan C e f α β)
    (hdom : C.Dominant (fun _ ↦ True) (integralRows e α β + (2 : ℂ) • D.rho))
    (hg : ∀ i, (f i Q.grading).re = integralContents α β ε δ i)
    (hi : (ABPTV.inCoordinates ρP X).IsIrreducible) (hlow : D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ)
    (hμ : D.IsHighestWeight μ (integralRows e α β)) : ABPTV.BottomLayerInput C X :=
  ⟨μ,integralRows e α β,integralContentWeight e α β ε δ,hi,hlow,hμ,
    compactDominant_of_real_highest C (μ := integralRows e α β)
      (F.real C (fun i ↦ α i) (fun j ↦ β j)) hμ,F.projection hdom,F.sign hg⟩

end IntegralCartan
end ClassicalFPP.SectionSix
