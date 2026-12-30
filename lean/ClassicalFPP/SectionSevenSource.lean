import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionSevenTransfer
import ClassicalFPP.SectionSixLeviFactorForm

/-! The initial Hermitian form on a residual factor is inherited
from the original module. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionFive (CompactRealization ResidualPosition ResidualSigns)
open ClassicalFPP.SectionSix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 2048
namespace ClassicalFPP.SectionSeven

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} [ρP : P.pairCoordinates.Presentation] {D : CompactWeightData P} {X : HC.{0} ρP.pair}
  {A' l : Type} [CommRing A'] [HopfAlgebra ℝ A'] [LieRing l] [LieAlgebra ℂ l]
  {R : GKCoordinates (ℂ ⊗[ℝ] A') l} [R.Presentation]
  {γ : PairConjugation R} {J : Representations.{0} R} {U T : CompactType A'}
  {h23 : ABPTV.Theorem23Statement P}

/-- The initial factor occurs either in the whole representation or
in the selected Levi. This identification does not refer to the
detecting compact type, whose occurrence is still to be proved. -/
inductive AtOrigin (D : CompactWeightData P) (X : HC.{0} ρP.pair) (h23 : ABPTV.Theorem23Statement P)
    (γ : PairConjugation R) (J : Representations.{0} R) : Prop where
  | whole (e : J.V ≃ₗ[ℂ] X.obj.V)
      (invariant : ∀ H : ABPTV.InvariantHermitianForm ρP X, ∃ G : J.InvariantHermitianForm γ,
        ∀ x y, G.toForm x y = H.toForm (e x) (e y))
  | product {B : Type} [CommRing B] [HopfAlgebra ℂ B]
      {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {C : BottomLayerCartan D Q}
      (I : ABPTV.BottomLayerInput C X)
      (L : IsLeviFactor (Q.leviPairConjugation C.realAdjoint) (I.selectedLevi h23).inducing γ J)
  | cover {B A₂ l₂ : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing A₂] [HopfAlgebra ℝ A₂]
      [LieRing l₂] [LieAlgebra ℂ l₂] {R₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) l₂} [R₂.Presentation]
      {γ₂ : PairConjugation R₂} {W : Representations.{0} R₂}
      {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {C : BottomLayerCartan D Q}
      (I : ABPTV.BottomLayerInput C X)
      (L : LeviCover (Q.leviPairConjugation C.realAdjoint)
        γ γ₂ (I.selectedLevi h23).inducing J W)

theorem atOrigin_of_position {μ : CompactType A} {η Δ : Dual ℂ D.h}
    (h : ResidualPosition D X μ η Δ h23 γ J U T) : AtOrigin D X h23 γ J := by
  cases h with
  | whole e pull _ _ => exact .whole e pull
  | product I _ _ L _ _ _ _ _ _ _ _ _ _ => exact .product I (.mk L)

theorem atOrigin_of_spinPosition {μ : CompactType A} {η Δ : Dual ℂ D.h}
    (h : SpinPosition D X μ η Δ h23 γ J U T) : AtOrigin D X h23 γ J := by
  cases h with
  | ordinary h => exact atOrigin_of_position h
  | cover I _ _ L _ _ _ _ _ _ _ _ => exact .cover I L

/-- Both the selected Levi theorem and the passage to a
factor are applied to the initial module only. -/
theorem AtOrigin.hermitian (h : AtOrigin D X h23 γ J)
    (H : ABPTV.InvariantHermitianForm ρP X) (hH : H.Nondegenerate)
    (hi : J.IsIrreducible) (ha : J.IsHarishChandra) (k : CompactRealization γ) :
    ∃ G : J.InvariantHermitianForm γ, G.toForm.Nondegenerate := by
  cases h with
  | whole e pull =>
    obtain ⟨G, he⟩ := pull H
    refine ⟨G, ?_, ?_⟩
    · intro x hx
      apply e.injective
      rw [map_zero]
      apply hH.1
      intro y
      obtain ⟨y, rfl⟩ := e.surjective y
      rw [← he, hx]
    intro x hx
    apply e.injective
    rw [map_zero]
    apply hH.2
    intro y
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [← he, hx]
  | product I L =>
    obtain ⟨B, hB⟩ := (I.selectedLevi_hermiticity h23).mp ⟨H, hH⟩
    exact L.hermitian (I.selectedLevi h23).irreducible B hB hi (J.admissible ha) k
  | cover I L =>
    obtain ⟨b,hb⟩ := (I.selectedLevi_hermiticity h23).mp ⟨H,hH⟩
    refine L.factor_form b ?_ hi (J.admissible ha) k
    intro he
    let _ := (I.selectedLevi h23).irreducible.1
    obtain ⟨y,hy⟩ := exists_ne (0 : (I.selectedLevi h23).inducing.V)
    exact hy (hb.1 y fun z ↦ by rw [he]; rfl)

theorem occurs_of_signs (h : ResidualSigns γ J U T) : T.Occurs J.coaction := by
  by_contra hn
  obtain ⟨B, x, y, hneg⟩ := h
  have hy : y.val ∈ (⊥ : Submodule ℂ J.V) :=
    (CompactType.isotypic_eq_bot_of_absent _ _ hn).le y.property
  rw [Submodule.mem_bot] at hy
  simp [hy] at hneg

end ClassicalFPP.SectionSeven
