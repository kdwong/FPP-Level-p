import AlgebraicFPP.SpinRetainedRanks
import AlgebraicFPP.SpinZeroDimensions
import AlgebraicFPP.SignatureSpinPair
import AlgebraicFPP.SignatureSpinExchange
import AlgebraicFPP.SignatureDefiningPlanes
import AlgebraicFPP.SignatureLineTensor

/-! The same ordered real rows for Lemma 7.1 and the two representations in its compact tensor. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open CompactFactor SectionSeven Langlands.LinearAlgebraicGroups
open scoped Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD

open SectionSeven.Axes
variable {n c : ℕ}
local notation "Row₁" => CompactRowIndex (Fin ε) (Fin a)
local notation "Row₂" => CompactRowIndex (Fin δ) (Fin b)
open CliffordAlgebra SpinClifford SectionSeven.Axes.RealFrame LieModule
variable (s : PlaneSigns a b ε δ) {α : Weight a} {β : Weight b}
local notation "e₀" => s.basis (basis₀)
variable {μ : CompactType A₀} {d : ℕ}

/-- The compact factors of the detecting tensor in the same frame
as the differential of the lowest type. -/
def SpinLinePlanes (f : RealFrame Row₁ Row₂ n c) (μ : CompactType A₀)
    (allowed : CompactType A₀ → Prop) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
      (r : RationalRepresentation A₀ V) (σ : CompactType A₀),
    DualPlaneType (signaturePlane P hθ f) r (smallRow n c) ∧ SpinPlanePair P hθ f μ σ ∧
      allowed = fun τ ↦ τ.Occurs (compactTensor r σ)

variable [P.pairCoordinates.Presentation]

theorem signature_line_planes_on_side
    (hp : HasSignatureAction P)
    (hN : D.HasKillingNorm) (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hc : ∀ x : ℂ ⊗[ℝ] A₀, x*x = x → x = 0 ∨ x = 1)
    (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
    (hμ : D.IsHighestWeight μ (spinRows (e₀) α β))
    (ha : Antitone α) (hb : Antitone β)
    (hz : ∀ i, SectionSeven.contents α β ε δ i = 0)
    (ht : 0 < c) (f : RealFrame Row₁ Row₂ (c+d) c)
    {leftOK rightOK : Prop} (hf : ShortSide f leftOK rightOK) :
    ∃ allowed, SpinTensor (e₀) α β ε δ leftOK rightOK allowed ∧ SpinLinePlanes P hθ f μ allowed := by
  have hr : ∀ γ : D.h.root, 0 < (γ.1 D.positiveElement).re →
      RowCoroot (e₀) Sum.inl ε (D.coroot γ) ∨ RowCoroot (e₀) Sum.inr δ (D.coroot γ) := by
    intro γ hγ
    rw [hpos] at hγ
    exact s.coroot (basis₀) _ (signature_positive_coroot P hθ D hD hε hδ γ hγ)
  obtain ⟨h₁,h₂⟩ := full_zero_ranks ha hb hε hδ hz
  have hn : 0 < c+d := by omega
  have hx := spinRows_toralUnit_square P hθ D hD s ha hb hε hδ hz
  rcases f with ⟨u,v⟩ | ⟨u,v⟩
  · have hu := Fintype.card_congr u
    have hv := Fintype.card_congr v
    simp only [CompactRowIndex,Fintype.card_sum,Fintype.card_fin] at hu hv
    have h : rightOK := hf
    obtain ⟨r,hl₀,hr₀⟩ := bottom_defining_planes P hθ D hD s u v hp hA hc
    obtain ⟨r',hr'⟩ := top_defining_row P hθ D hD s hp hA hc
    obtain ⟨x,hw⟩ := exists_clifford_row (β := β) (δ := δ) ha hε (by omega)
    obtain ⟨σ,hσ⟩ := highest_clifford_left hA hc hμ ha hb hr hr' hw
    refine ⟨_,SpinTensor.right h r hr₀ σ x hw hσ,
      RowSpace δ b,inferInstance,inferInstance,inferInstance,r,σ,hl₀,?_,rfl⟩
    exact signature_spin_pair P hθ D hD (.first u v) hn ht hN hA hc hε hδ hpos hμ hσ hx
      (fun F G z w h₀ ↦ signature_spin_exchange_left P hθ D hD F G z w s u v h₀ hw)
  have hu := Fintype.card_congr u
  have hv := Fintype.card_congr v
  simp only [CompactRowIndex,Fintype.card_sum,Fintype.card_fin] at hu hv
  have h : leftOK := hf
  obtain ⟨r,hl₀,hr₀⟩ := top_defining_planes P hθ D hD s u v hp hA hc
  obtain ⟨r',hr'⟩ := bottom_defining_row P hθ D hD s hp hA hc
  obtain ⟨x,hw⟩ := exists_clifford_row (β := α) (δ := ε) hb hδ (by omega)
  obtain ⟨σ,hσ⟩ := highest_clifford_right hA hc hμ ha hb hr hr' hw
  refine ⟨_,SpinTensor.left h r hr₀ σ x hw hσ,
    RowSpace ε a,inferInstance,inferInstance,inferInstance,r,σ,hl₀,?_,rfl⟩
  exact signature_spin_pair P hθ D hD (.second u v) hn ht hN hA hc hε hδ hpos hμ hσ hx
    (fun F G z w h₀ ↦ signature_spin_exchange_right P hθ D hD F G z w s u v h₀ hw)

theorem signature_line_planes_in_frame
    (hp : HasSignatureAction P)
    (hN : D.HasKillingNorm) (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hc : ∀ x : ℂ ⊗[ℝ] A₀, x*x = x → x = 0 ∨ x = 1)
    (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
    (hμ : D.IsHighestWeight μ (spinRows (e₀) α β))
    (ha : Antitone α) (hb : Antitone β)
    (hz : ∀ i, SectionSeven.contents α β ε δ i = 0)
    (ht : 0 < c) (f : RealFrame Row₁ Row₂ (c+d) c) :
    ∃ allowed, LineTensor (e₀) α β ε δ allowed ∧ SpinLinePlanes P hθ f μ allowed :=
  signature_line_planes_on_side P hθ D hD s hp hN hA hc hε hδ hpos hμ ha hb hz ht f
    (whole_short_side ha hb hε hδ hz f)

theorem signature_line_planes
    (hp : HasSignatureAction P)
    (hN : D.HasKillingNorm) (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hc : ∀ x : ℂ ⊗[ℝ] A₀, x*x = x → x = 0 ∨ x = 1)
    (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hpos : D.positiveElement = signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD)
    (hμ : D.IsHighestWeight μ (spinRows (e₀) α β))
    (ha : Antitone α) (hb : Antitone β)
    (hz : ∀ i, SectionSeven.contents α β ε δ i = 0)
    (he : (zeroSet (SectionSeven.contents α β ε δ)).card = c) (hd : (ε + δ) % 2 = d)
    (ht : 0 < c) :
    ∃ (f : RealFrame Row₁ Row₂ (c+d) c) (allowed : CompactType A₀ → Prop),
      LineTensor (e₀) α β ε δ allowed ∧ SpinLinePlanes P hθ f μ allowed := by
  have hs := whole_spin_dimensions ha hb hε hδ hz
  dsimp only at hs
  rw [he,hd] at hs
  have hf : Nonempty (RealFrame Row₁ Row₂ (c+d) c) := by
    rcases hs with ⟨hu,hv⟩ | ⟨hu,hv⟩
    · exact ⟨.first (Fintype.equivFinOfCardEq hu).symm (Fintype.equivFinOfCardEq hv).symm⟩
    exact ⟨.second (Fintype.equivFinOfCardEq hu).symm (Fintype.equivFinOfCardEq hv).symm⟩
  obtain ⟨f⟩ := hf
  exact ⟨f,signature_line_planes_in_frame P hθ D hD s hp hN hA hc hε hδ hpos hμ
    ha hb hz ht f⟩

end ClassicalFPP.SectionSix
