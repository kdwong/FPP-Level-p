import AlgebraicFPP.DefiningRowHighest
import AlgebraicFPP.SpinRowEstimates

/-! The highest type after a single dominant shift and the two
Clifford shifts at the end of an even row. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.RootData
open ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2850
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
open Module ClassicalFPP.SectionSix

variable {a b ε δ : ℕ} {α : Weight a} {β : Weight b}
  {e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h)}
  {μ : CompactType A₀}

theorem highest_axis_shift
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hconn : ∀ f : ℂ ⊗[ℝ] A₀, f * f = f → f = 0 ∨ f = 1)
    (hμ : D.IsHighestWeight μ (spinRows e α β)) (ha : Antitone α) (hb : Antitone β)
    (hr : ∀ γ : D.h.root, 0 < (γ.1 D.positiveElement).re →
      RowCoroot e Sum.inl ε (D.coroot γ) ∨ RowCoroot e Sum.inr δ (D.coroot γ))
    {n d : ℕ} (r : Fin n → Fin a ⊕ Fin b)
    {c : RationalRepresentation A₀ (RowSpace d n)}
    (hc : DefiningRow (fun i ↦ e (r i)) c) (s : CompactRowIndex (Fin d) (Fin n))
    {w : Fin a → ℤ} {z : Fin b → ℤ}
    (hw : RowChamber ε (spinCoordinate w)) (hz : RowChamber δ (spinCoordinate z))
    (hs : spinRows e α β + compactRowCartanWeight (fun i ↦ e (r i)) s = shiftedRows e w z) :
    ∃ τ : CompactType A₀, D.IsHighestWeight τ (shiftedRows e w z) := by
  rw [← hs]
  apply hc.highest hA hconn hμ s
  intro γ hγ
  obtain ⟨h,B,hB,hu,hx⟩ :=
    spin_row_estimate e ha hb hw hz (D.coroot γ) (hr γ hγ)
  rw [hs]
  refine ⟨h,fun i ↦ ?_⟩
  exact lt_of_le_of_lt ((le_abs_self _).trans
    (compactRowCartanWeight_bound (fun j ↦ e (r j) (D.coroot γ)) hB
      (fun j ↦ hx (r j)) i)) hu

theorem highest_clifford_left
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hconn : ∀ f : ℂ ⊗[ℝ] A₀, f * f = f → f = 0 ∨ f = 1)
    (hμ : D.IsHighestWeight μ (spinRows e α β)) (ha : Antitone α) (hb : Antitone β)
    (hr : ∀ γ : D.h.root, 0 < (γ.1 D.positiveElement).re →
      RowCoroot e Sum.inl ε (D.coroot γ) ∨ RowCoroot e Sum.inr δ (D.coroot γ))
    {c : RationalRepresentation A₀ (RowSpace ε a)}
    (hc : DefiningRow (fun i ↦ e (.inl i)) c)
    {w : Fin a → ℤ} (hw : CliffordRow ε α w) :
    ∃ τ : CompactType A₀, D.IsHighestWeight τ (shiftedRows e w (fun j ↦ β j)) := by
  have hd := (hw.neighbor ha).dominant ha
  rcases hw with ⟨_,rfl⟩ | ⟨_,i,_,_,rfl⟩
  · exact ⟨μ,hμ⟩
  exact highest_axis_shift hA hconn hμ ha hb hr Sum.inl hc (.inr (.inr i))
    (w := addAxis (ε := ε) α (.inr (.inr i))) (z := fun j ↦ β j)
    hd (original_chamber δ hb)
    (shiftedRows_add_left e (α := α) (ε := ε) (.inr (.inr i)) _)

theorem highest_clifford_right
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hconn : ∀ f : ℂ ⊗[ℝ] A₀, f * f = f → f = 0 ∨ f = 1)
    (hμ : D.IsHighestWeight μ (spinRows e α β)) (ha : Antitone α) (hb : Antitone β)
    (hr : ∀ γ : D.h.root, 0 < (γ.1 D.positiveElement).re →
      RowCoroot e Sum.inl ε (D.coroot γ) ∨ RowCoroot e Sum.inr δ (D.coroot γ))
    {c : RationalRepresentation A₀ (RowSpace δ b)}
    (hc : DefiningRow (fun j ↦ e (.inr j)) c)
    {z : Fin b → ℤ} (hz : CliffordRow δ β z) :
    ∃ τ : CompactType A₀, D.IsHighestWeight τ (shiftedRows e (fun i ↦ α i) z) := by
  have hd := (hz.neighbor hb).dominant hb
  rcases hz with ⟨_,rfl⟩ | ⟨_,j,_,_,rfl⟩
  · exact ⟨μ,hμ⟩
  exact highest_axis_shift hA hconn hμ ha hb hr Sum.inr hc (.inr (.inr j))
    (w := fun i ↦ α i) (z := addAxis (ε := δ) β (.inr (.inr j)))
    (original_chamber ε ha) hd
    (shiftedRows_add_right e (β := β) (δ := δ) (.inr (.inr j)) _)

end ClassicalFPP.SectionSeven
