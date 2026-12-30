import SharedGK.Modules.Basic
import AlgebraicFPP.CoveredComparison
import ClassicalFPP.SectionEightReciprocity
import ClassicalFPP.SectionEightIntervalSpectrum
import ClassicalFPP.SectionEightResidualPieri

/-! Detection by a pair of exterior coordinates in the original representation. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open CategoryTheory Langlands.HarishChandra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2400
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open ABPTV SectionFive RationalComodule

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation] {D : CompactWeightData P} {n : ℕ}

  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  {X : Langlands.HarishChandra.HC.{0} ρP.pair} {μ : CompactType A₀}
  {m : Fin n → ℤ} {hm : Antitone m} {hp : ∀ i j, m i % 2 = m j % 2}
  {d δ r : ℕ} {t ε : ℤ}

/-- Position of the two specified residual types, including the case in which
the residual factor is the entire module. All forms in the comparison
are defined on an algebraic Harish-Chandra module. -/
inductive PlanePosition (D : CompactWeightData P) (X : Langlands.HarishChandra.HC.{0} ρP.pair)
    (μ : CompactType A₀) (η ν : Module.Dual ℂ D.h) (x : Fin r → ℝ) (δ : ℕ) (t ε : ℝ) : Prop where
  | mk {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
      {R : GKCoordinates (ℂ ⊗[ℝ] A) l} [L : R.Presentation] {γ : PairConjugation R}
      (Z : HC.{0} L.pair) (U τ : CompactType A)
      (simple : Simple Z) (pts : SectionFive.CompactRealization γ)
      (pos : U.Occurs (inCoordinates L Z).coaction → τ.Occurs (inCoordinates L Z).coaction →
        SectionSeven.SpinPosition D X μ η (ν - η) (ABPTV.theorem23 P) γ (inCoordinates L Z) U τ)
      (comparison : ∀ k (h : r = k+1), Nonempty (PlaneComparison L γ Z U τ
        (fun i : Fin (k+1) ↦ x (Fin.cast h.symm i)) δ t ε))

theorem PlanePosition.indefinite {η ν : Module.Dual ℂ D.h} {x : Fin r → ℝ} {s a : ℝ}
    (Z : PlanePosition D X μ η ν x δ s a)
    (H : ABPTV.InvariantHermitianForm (P := P) ρP X) (hH : H.Nondegenerate) (hlow : D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρP X).coaction μ)
    (ht : |s| ≤ 1/2) (ha : a*s = -|s|) (hx : Antitone x) (hn : ∀ i, 0 ≤ x i)
    {I : Set (Fin r)} (hI : Moving x (δ:ℝ) s I)
    (hdom : ∀ {B : Type} [CommRing B] [HopfAlgebra ℂ B]
      {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] (T : BottomLayerCartan D Q), T.compactDominant ν)
    (hneigh : ∃ θ, D.IsHighestWeight θ ν ∧ D.IsNeighbor μ θ) :
    IndefiniteOn H.toForm (ABPTV.firstLevel ρP D X) := by
  cases r with
  | zero =>
    obtain ⟨i,_⟩ := hI.nonempty
    exact Fin.elim0 i
  | succ k =>
    cases Z with
    | @mk A l _ _ _ _ R L γ J U τ hs pts pos comp =>
      obtain ⟨M⟩ := comp k rfl
      exact covered_factor_indefinite (L := L) J H hH hlow hs pts pos M.form
        (M.signs ht ha hx hn hI) hdom hneigh

namespace StarCoordinates
variable (C : StarCoordinates D n)
local notation "S" => Sites.ofWeight m hm hp

theorem residual_indefinite {x : Fin r → ℝ}
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hconn : ∀ e : ℂ ⊗[ℝ] A₀, e * e = e → e = 0 ∨ e = 1)
    (H : ABPTV.InvariantHermitianForm (P := P) ρP X) (hH : H.Nondegenerate) (hlow : D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρP X).coaction μ)
    (hμ : D.IsHighestWeight μ (C.weight m)) (L : Longest (S) d t)
    (e : Fin r ⊕ (Fin r ⊕ Fin δ) ≃ Fin d) (hx : Antitone x) (hn : ∀ i, 0 ≤ x i)
    (pos : 2 ≤ d → ∀ ε, Permitted (S) d t ε → PlanePosition D X μ (C.weight m)
      (C.weight (newRow (S) m d t ε)) x δ ((t:ℝ)/2) (ε:ℝ))
    {I : Set (Fin r)} (move : Moving x (δ:ℝ) ((t:ℝ)/2) I) :
    IndefiniteOn H.toForm (ABPTV.firstLevel ρP D X) := by
  obtain ⟨i,_⟩ := move.nonempty
  have hd : 2 ≤ d := by have := i.isLt; have := Longest.length e; omega
  obtain ⟨ε,hs,ht,hb⟩ := L.direction
  have h : Permitted (S) d t ε := ⟨hs,ht,hb⟩
  obtain ⟨hdom,hneigh⟩ := C.permitted_neighbor hA hconn hμ L.toRetains hd h
  exact (pos hd ε h).indefinite H hH hlow L.twist_bound h.end_value hx hn move
    (fun {_} _ _ {_} _ T ↦ hdom T) hneigh

end StarCoordinates
end ClassicalFPP.SectionEight
