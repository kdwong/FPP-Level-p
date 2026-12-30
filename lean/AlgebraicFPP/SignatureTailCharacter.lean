import SharedGK.Modules.Basic
import AlgebraicFPP.LeviFactorRealCharacter
import AlgebraicFPP.OrthogonalTailInclusion
import AlgebraicFPP.SignatureKilling

/-! Restriction of the normalized Levi parameter to the retained real factor. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open CompactFactor
attribute [local instance 100] LieRing.ofAssociativeRing

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))) [ρP : P.pairCoordinates.Presentation]
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]

local notation "φ" => signaturePairedComplexificationEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "X₀" => Q.grading.val


open SectionSeven
variable {r t : ℕ} (hr : r ≤ a) (ht : t ≤ b)
local notation "l₀" => SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t)
local notation "j₀" => tailAxes (ε := ε) (δ := δ) hr ht
local notation "S₀" => Set.range (j₀)
local notation "ψ" => signaturePairedComplexificationEquiv (Fin ε) (Fin r) (Fin δ) (Fin t)
open CategoryTheory
variable [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t))]
  [IsKilling ℝ (SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t))]

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The parameter is restricted using a product decomposition whose first
inclusion is the prescribed inclusion on the paired matrix coordinates. -/
def HasTailCharacter (ξ₀ : Dual ℂ Q.C.h) (π : (ℂ ⊗[ℝ] l₀) →ₗ⁅ℂ⁆ Module.End ℂ V) : Prop :=
  ∃ (S : Type) (_ : LieRing S) (_ : LieAlgebra ℂ S)
    (E : ((ℂ ⊗[ℝ] l₀) × S) ≃ₗ⁅ℂ⁆ Q.l) (T : PositiveCartan (ℂ ⊗[ℝ] l₀))
    (F : CartanFactor Q T E),
    (∀ x, ((φ) (E (x,0)).val).val.submatrix (j₀) (j₀) = ((ψ) x).val) ∧
    HasInfinitesimalCharacter π (T.centralCharacter (ξ₀.comp F.inclusion.toLinearMap))

theorem HasTailCharacter.real {ξ₀ : Dual ℂ Q.C.h} {π : (ℂ ⊗[ℝ] l₀) →ₗ⁅ℂ⁆ Module.End ℂ V}
    (h : HasTailCharacter P Q hr ht ξ₀ π) (hparameterReal : ξ₀ ∈ Q.C.rootSystem.rootSpan ℝ) :
    ∃ T : PositiveCartan (ℂ ⊗[ℝ] l₀), T.HasRealInfinitesimalCharacter π := by
  obtain ⟨_,_,_,_,T,F,_,hχ⟩ := h
  obtain ⟨Λ,hΛ⟩ := dominant_character_of_real_weight T ⟨_,F.real_restriction hparameterReal⟩
  refine ⟨T,Λ,?_⟩
  rw [hΛ]
  exact hχ

variable {A₁ A₂ S : Type}
  [CommRing A₁] [HopfAlgebra ℝ A₁] [CommRing A₂] [HopfAlgebra ℝ A₂]
  [LieRing S] [LieAlgebra ℂ S]
  {P₁ : GKCoordinates (ℂ ⊗[ℝ] A₁)
    (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t))} [P₁.Presentation]
  {P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) S} [P₂.Presentation]
  {Γ : PairConjugation Q.leviPair} {γ₁ : PairConjugation P₁} {γ₂ : PairConjugation P₂}
  {Z : Representations.{0} Q.leviPair} {J : Representations.{0} P₁} {W : Representations.{0} P₂}

theorem signature_tail_character (M : LeviCover Γ γ₁ γ₂ Z J W) (hw : W.IsIrreducible)
    {ξ₀ : Dual ℂ Q.C.h} (hZ : Q.HasLeviInfinitesimalCharacter Z ξ₀)
    (hj : ∀ x, ((φ) (M.map.lie (x,0)).val).val.submatrix (j₀) (j₀) = ((ψ) x).val) :
    HasTailCharacter P Q hr ht ξ₀ J.action := by
  obtain ⟨T,⟨F⟩⟩ := CartanFactor.exists_first (Q := Q) M.map.lie
  exact ⟨S,_,_,M.map.lie,T,F,hj,M.first_character hw.1 (F.character Z ξ₀ hZ)⟩

end ClassicalFPP.SectionSix
