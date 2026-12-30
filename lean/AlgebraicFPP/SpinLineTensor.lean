import AlgebraicFPP.SpinAxisHighest
import ClassicalFPP.SectionSevenLineTensor

/-! Existence of the compact tensor in Lemma 7.1 whenever the
zero block contains a real line. -/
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

theorem exists_clifford_row (ha : Antitone α) (he : ε ≤ 1)
    (hp : 0 < 2 * zeroRank α β ε δ + ε) :
    ∃ w, CliffordRow ε α w := by
  by_cases h : ε = 1
  · exact ⟨_,Or.inl ⟨h,rfl⟩⟩
  have h₀ : ε = 0 := by omega
  have hl : 0 < SectionFive.zeroLength α := by
    have hr : 0 < zeroRank α β ε δ := by omega
    exact hr.trans_le (min_le_left _ _)
  have := SectionFive.zeroLength_le α
  let i : Fin a := ⟨a-1,by omega⟩
  have hi : i.val + 1 = a := by dsimp [i]; omega
  have hz : α i = 0 := (SectionFive.zero_iff_tail ha i).mpr (by omega)
  exact ⟨_,Or.inr ⟨h₀,i,hi,hz,rfl⟩⟩

theorem exists_line_tensor
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hconn : ∀ f : ℂ ⊗[ℝ] A₀, f * f = f → f = 0 ∨ f = 1)
    (hμ : D.IsHighestWeight μ (spinRows e α β)) (ha : Antitone α) (hb : Antitone β)
    (hr : ∀ γ : D.h.root, 0 < (γ.1 D.positiveElement).re →
      RowCoroot e Sum.inl ε (D.coroot γ) ∨ RowCoroot e Sum.inr δ (D.coroot γ))
    {c : RationalRepresentation A₀ (RowSpace ε a)}
    {d : RationalRepresentation A₀ (RowSpace δ b)}
    (hc : DefiningRow (fun i ↦ e (.inl i)) c)
    (hd : DefiningRow (fun j ↦ e (.inr j)) d)
    (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hp : 0 < (zeroSet (contents α β ε δ)).card) :
    ∃ allowed, LineTensor e α β ε δ allowed := by
  have h₀ : 0 < min (2 * zeroRank α β ε δ + ε) (2 * zeroRank β α δ ε + δ) := by
    rw [(zero_dimensions ha hb hε hδ).1]
    exact hp
  obtain ⟨hl,hg⟩ := lt_min_iff.mp h₀
  rcases shorter α β hε hδ with hs | hs
  · obtain ⟨z,hz⟩ := exists_clifford_row hb hδ hg
    obtain ⟨σ,hσ⟩ := highest_clifford_right hA hconn hμ ha hb hr hd hz
    exact ⟨_,SpinTensor.left hs c hc σ z hz hσ⟩
  obtain ⟨w,hw⟩ := exists_clifford_row ha hε hl
  obtain ⟨σ,hσ⟩ := highest_clifford_left hA hconn hμ ha hb hr hc hw
  exact ⟨_,SpinTensor.right hs d hd σ w hw hσ⟩

end ClassicalFPP.SectionSeven
