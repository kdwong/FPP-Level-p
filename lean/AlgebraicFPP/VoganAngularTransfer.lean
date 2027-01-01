import SharedGK.Modules.Basic
import AlgebraicFPP.VoganSphericalBlock
import AlgebraicFPP.VoganSelectedRow

noncomputable section
open scoped Classical TensorProduct
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 650000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV SectionNine

variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) l} (R : P.Presentation)

namespace SectionNine
open Descent RationalComodule SectionTen WithConv CompactMultiplicity
open SectionFour SectionFive ActiveBlock CompactInduction
attribute [local instance 100] LieRing.ofAssociativeRing

variable {Γ : PairConjugation P}
open Representation.IntertwiningMap (toLinearMapl)


variable (Y : FullLevi) (X : HC.{0} R.pair) (δ : CompactType A) {n : ℕ}

/-- In (5.18)–(5.20) and (5.29)–(5.31) a block consists of all the
coordinates having the chosen degree. The ordering is inside that very
fibre, including any repeated exponents. -/
def FullLevi.Factors (Γ : PairConjugation P) (a : Fin n → ℕ)
    (kind : ℕ → FactorKind) (u : Fin n → ℝ) (labels : ℕ → CompactType A → Prop) : Prop :=
  ∀ k : Set.range a, ∃ (s : ℕ) (e : Fin (s+1) ≃ {i // a i = k.val})
      (ho : Antitone (fun j ↦ u (e j).val)),
    Y.Block R X δ (labels k.val) Γ (kind k.val) (fun j ↦ u (e j).val) ho

private theorem two_in_fibre {a : Fin n → ℕ} {k : ℕ} {s : ℕ}
    (e : Fin (s+1) ≃ {i // a i = k}) (h : 2 ≤ TypeC.multiplicity a k) :
    2 ≤ s+1 := by
  have he : s+1 = TypeC.multiplicity a k := by
    simpa only [TypeC.multiplicity,Fintype.card_fin,Fintype.card_subtype] using
      Fintype.card_congr e
  exact h.trans_eq he.symm

open Rows TypeC

/-- The real case of the signature comparison in Proposition 9.2,
including the two determinant parities. -/
theorem FullLevi.Factors.real (dw : SphericalAdjointStatement)
    (label : (Fin n → ℕ) → CompactType A)
    {μ : Fin n → ℕ} (hm : Admissible n μ) {u : Fin (n - column μ 2) → ℝ}
    (h : Y.Factors R X (label μ) Γ (realDegrees μ) realKind u
      (fun k θ ↦ θ = label (orthogonalSmall μ k))) :
    HasAngularFactors (realDegrees μ) realKind u (fun k F ↦
      ∀ B : (inCoordinates R X).InvariantHermitianForm Γ, B.toForm.Nondegenerate →
        (∃ v ∈ (label μ).isotypic (inCoordinates R X).coaction, 0 < (B.toForm v v).re) →
        ∀ τ, RealChange μ F (decide (k.val = 1)) τ →
          VoganFactorTransfer R X B (label τ) F) := by
  intro k
  obtain ⟨s,e,ho,hY⟩ := h k
  obtain ⟨hr,hT⟩ := hY.transfer R Y X (label μ) _ dw
  refine ⟨s,e,ho,hr,?_⟩
  intro B hB hp τ hτ
  obtain ⟨hc,ht⟩ := hτ.selected (k := k.val) hm rfl
  exact hT (two_in_fibre e hc) B hB hp (label τ) (congrArg label ht)

/-- The quaternionic case of the same comparison. For the block of
degree zero the selected type is the traceless exterior square. -/
theorem FullLevi.Factors.quaternionic (dw : SphericalAdjointStatement)
    (label : (Fin n → ℕ) → CompactType A → Prop)
    {μ : Fin n → ℕ} {u : Fin n → ℝ}
    (h : Y.Factors R X δ Γ μ quaternionicKind u
      (fun k ↦ label (symplecticSmall μ k))) :
    HasAngularFactors μ quaternionicKind u (fun _ F ↦
      ∀ B : (inCoordinates R X).InvariantHermitianForm Γ, B.toForm.Nondegenerate →
        (∃ v ∈ δ.isotypic (inCoordinates R X).coaction, 0 < (B.toForm v v).re) →
        ∀ τ, Change μ F τ → ∀ θ, label τ θ → VoganFactorTransfer R X B θ F) := by
  intro k
  obtain ⟨s,e,ho,hY⟩ := h k
  obtain ⟨hr,hT⟩ := hY.transfer R Y X δ _ dw
  refine ⟨s,e,ho,hr,?_⟩
  intro B hB hp τ hτ θ hθ
  obtain ⟨hc,ht⟩ := hτ.selected (k := k.val) rfl
  rw [ht] at hθ
  exact hT (two_in_fibre e hc) B hB hp θ hθ

#print axioms FullLevi.Factors.real
#print axioms FullLevi.Factors.quaternionic
end SectionNine
end ClassicalFPP
