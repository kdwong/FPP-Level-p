import AlgebraicFPP.SpinAxisHighest
import ClassicalFPP.SectionSevenProjectedRows
import ClassicalFPP.SectionSevenOrthogonalRows

/-! The compact tensor of Lemma 7.1 on a proper residual factor.
In a tie the exterior rows decide the side of Clifford multiplication. -/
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

theorem OrthogonalRows.positive_coroot (R : OrthogonalRows e ε δ)
    (hε : ε ≤ 1) (hδ : δ ≤ 1) (γ : D.h.root) (hp : 0 < (γ.1 D.positiveElement).re) :
    RowCoroot e Sum.inl ε (D.coroot γ) ∨ RowCoroot e Sum.inr δ (D.coroot γ) := by
  have h : γ.1.toLinear ∈ Set.range (fun ρ : D.h.root ↦ ρ.1.toLinear) := ⟨γ,rfl⟩
  rw [R.roots] at h
  rcases h with hr | hr
  · exact Or.inl (row_coroot e Sum.inl hε Sum.inl_injective D.positiveElement
      (D.coroot γ) γ.1.toLinear R.first_pos R.first_order hr hp
      (D.coroot_normalized γ) (R.coroot γ))
  exact Or.inr (row_coroot e Sum.inr hδ Sum.inr_injective D.positiveElement
    (D.coroot γ) γ.1.toLinear R.second_pos R.second_order hr hp
    (D.coroot_normalized γ) (R.coroot γ))

private theorem clifford_zero {n : ℕ} (he : ε ≤ 1) (h : 0 < 2*n + ε) :
    ∃ w, CliffordRow ε (0 : Weight n) w := by
  by_cases h₁ : ε = 1
  · exact ⟨_,Or.inl ⟨h₁,rfl⟩⟩
  let i : Fin n := ⟨n-1,by omega⟩
  exact ⟨_,Or.inr ⟨by omega,i,by dsimp [i]; omega,rfl,rfl⟩⟩

theorem exists_retained_tensor {r t : ℕ}
    {f : Basis (Fin r ⊕ Fin t) ℂ (Dual ℂ D.h)}
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hconn : ∀ z : ℂ ⊗[ℝ] A₀, z * z = z → z = 0 ∨ z = 1)
    (hμ : D.IsHighestWeight μ (spinRows f 0 0))
    (rows : OrthogonalRows f ε δ)
    {c : RationalRepresentation A₀ (RowSpace ε r)}
    {d : RationalRepresentation A₀ (RowSpace δ t)}
    (hc : DefiningRow (fun i ↦ f (.inl i)) c)
    (hd : DefiningRow (fun j ↦ f (.inr j)) d)
    (ha : Antitone α) (hb : Antitone β) (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (h₁ : r = zeroRank α β ε δ) (h₂ : t = zeroRank β α δ ε)
    (hp : 0 < (zeroSet (contents α β ε δ)).card) :
    ∃ allowed, RetainedTensor f α β ε δ allowed := by
  have h₀ : 0 < min (2*r + ε) (2*t + δ) := by
    rw [h₁,h₂,(zero_dimensions ha hb hε hδ).1]
    exact hp
  have hr := rows.positive_coroot hε hδ
  have hz (n : ℕ) : Antitone (0 : Weight n) := fun _ _ _ ↦ le_rfl
  obtain ⟨hl,hg⟩ := lt_min_iff.mp h₀
  rcases shorter α β hε hδ with hs | hs
  · obtain ⟨z,hz'⟩ := clifford_zero hδ hg
    obtain ⟨σ,hσ⟩ := highest_clifford_right hA hconn hμ (hz r) (hz t) hr hd hz'
    exact ⟨_,SpinTensor.left hs c hc σ z hz' hσ⟩
  obtain ⟨w,hw⟩ := clifford_zero hε hl
  obtain ⟨σ,hσ⟩ := highest_clifford_left hA hconn hμ (hz r) (hz t) hr hc hw
  exact ⟨_,SpinTensor.right hs d hd σ w hw hσ⟩

end ClassicalFPP.SectionSeven
