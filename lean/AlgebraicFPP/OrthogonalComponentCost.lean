import AlgebraicFPP.OrientedPlaneGram
import AlgebraicFPP.PlaneDifferenceMetric
import AlgebraicFPP.OrientedShift
import AlgebraicFPP.OrthogonalGradeCentres
import AlgebraicFPP.OrthogonalTypeConstraints

/-! The ordinary unitary norm on the selected coordinates of the
lowest compact type, with the same translation on both rows. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open SectionSeven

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
local notation "coords" => signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "𝔤" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)

variable (s : PlaneSigns a b ε δ)
local notation "e₀" => s.basis (basis₀)

variable {p q : ℕ} {α : Weight a} {β : Weight b} {t z : ℝ}
  {R : GradedRows α β ε δ t z p q} {d : UnitaryBlockDatum p q}
local notation "ω" => orthogonalUnitaryWeight (e₀) R.top R.bottom

private theorem weight_sum_difference {V : Type} [AddCommGroup V] [Module ℂ V] [Module ℝ V]
    [IsScalarTower ℝ ℂ V] (E : Fin p ⊕ Fin q → V) (v w : UnitaryWeight p q) :
    ((∑ i, (w.top i : ℂ) • E (.inl i)) + ∑ j, (w.bottom j : ℂ) • E (.inr j)) -
      ((∑ i, (v.top i : ℂ) • E (.inl i)) + ∑ j, (v.bottom j : ℂ) • E (.inr j)) =
      ∑ j, (w.shiftedEntries j - v.shiftedEntries j) • E j := by
  have scalar (x : ℝ) (y : V) : (x : ℂ) • y = x • y :=
    IsScalarTower.algebraMap_smul ℂ x y
  simp only [UnitaryWeight.shifted_sub,Fintype.sum_sum_type,
    UnitaryWeight.entries,Sum.elim_inl,Sum.elim_inr,sub_smul,Finset.sum_sub_distrib,scalar]

private theorem plane_weight_difference (v w : UnitaryWeight p q) :
    ω w - ω v = ∑ j, (w.shiftedEntries j - v.shiftedEntries j) • (e₀) (R.inclusion j) :=
  weight_sum_difference (fun j ↦ (e₀) (R.inclusion j)) v w


private theorem translated_cost {J V : Type} [Fintype J] [DecidableEq J]
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (e : Basis J ℂ V) (B : LinearMap.BilinForm ℝ V)
    (hs : B.IsSymm) (hp : ∀ v, v ≠ 0 → 0 < B v v)
    (hd : ∀ i j, B (e i) (e i) = B (e j) (e j))
    (ho : 3 ≤ Fintype.card J → ∀ i j, i ≠ j → B (e i) (e j) = 0)
    (r : (Fin p ⊕ Fin q) ↪ J) (x : J → ℝ) (v w : UnitaryWeight p q)
    (t : ℝ) (hx : ∀ j, x (r j) = v.shiftedEntries j + t)
    (ht : w.rowTotal = v.rowTotal) (μ ρ Δ : V)
    (he : μ + ρ = realCoordinateWeightMap e x)
    (hΔ : Δ = ∑ j, (w.shiftedEntries j - v.shiftedEntries j) • e (r j))
    (hn : B (μ+ρ) (μ+ρ) ≤ B (μ+Δ+ρ) (μ+Δ+ρ)) :
    v.cost ≤ w.cost := by
  rw [UnitaryWeight.entries_cost,UnitaryWeight.entries_cost]
  rw [add_right_comm μ Δ ρ,he,hΔ] at hn
  exact plane_cost_comparison e B hs hp hd ho r x v.shiftedEntries w.shiftedEntries
    t hx (v.shifted_sum w ht) hn

include C in
theorem plane_component_cost_le (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
    (μ : Dual ℂ D.h)
    (h₁ : ∀ i, (e₀).repr μ (.inl i) = (((α i : ℝ) + t : ℝ) : ℂ))
    (h₂ : ∀ j, (e₀).repr μ (.inr j) = (((β j : ℝ) + t : ℝ) : ℂ))
    {u : ℝ} (hR : R.Matches d u) (w : UnitaryWeight p q)
    (ht : w.rowTotal = d.lowestWeight.rowTotal)
    (hn : D.cost μ ≤ D.cost (μ + (ω w - ω d.lowestWeight))) :
    d.lowestWeight.cost ≤ w.cost := by
  let x := fun i ↦ (planeSite α β ε δ i : ℝ) + t
  have he : μ + 2 • D.rho = realCoordinateWeightMap (e₀) x := by
    have hr : (2 : ℕ) • D.rho = (2 : ℂ) • D.rho :=
      (two_smul ℕ D.rho).trans (two_smul ℂ D.rho).symm
    exact (congrArg (μ + ·) hr).trans
      ((oriented_shifted_weight P hθ D hD s hε hδ hpos μ α β t h₁ h₂).trans
        (s.weightMap (H := D.h) (basis₀) x).symm)
  have hx (j : Fin p ⊕ Fin q) :
      x (R.inclusion j) = d.lowestWeight.shiftedEntries j + (u + t) := by
    cases j with
    | inl i => exact (congrArg (· + t) (hR.top i)).trans (add_assoc _ u t)
    | inr i => exact (congrArg (· + t) (hR.bottom i)).trans (add_assoc _ u t)
  obtain ⟨hd,ho⟩ := oriented_plane_gram P hθ D Q C hD s hε hδ
  exact translated_cost (e₀) D.weightForm D.symmetric D.positive hd ho
    R.inclusion x d.lowestWeight w (u + t) hx ht μ (2 • D.rho)
    (ω w - ω d.lowestWeight) he
    (plane_weight_difference P hθ D hD s (R := R) d.lowestWeight w) hn

end ClassicalFPP.SectionSix
