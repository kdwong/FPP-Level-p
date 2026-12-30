import AlgebraicFPP.SignatureRowAction
import AlgebraicFPP.GeneratedTensorSimple
import AlgebraicFPP.CompactScalarComparison
import ClassicalFPP.ConnectedLieSubspaces

/-! Irreducibility of the two spin factors together, and identification
by a highest vector in the dual tensor product. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2400
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {E I F K : Type} [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]
  {A : Type} [CommRing A] [HopfAlgebra ℝ A]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E I F K)]
  [IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)]
  (P : CartanPair A (SignatureRealLieAlgebra E I F K))
  (hθ : P.theta = signatureRealCartan E I F K)

local notation "L₁" => CompactRowIndex E I
local notation "L₂" => CompactRowIndex F K
local notation "g₀" => SignatureRealLieAlgebra E I F K
local notation "Φ" => signatureComplexificationEquiv E I F K
open Module SectionSeven.Axes SectionSeven.Axes.RealFrame RationalComodule
open Langlands.LinearAlgebraicGroups
variable {n c : ℕ}
  (f : RealFrame (CompactRowIndex E I) (CompactRowIndex F K) n c)
local notation "J" => OrthogonalCompactIndex E I F K
local notation "S₀" => orthogonalSignatureMatrix E I F K
local notation "color" => orthogonalRowColor E I F K
local notation "𝔱" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)
variable [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K)]
open CliffordAlgebra SpinClifford SectionSeven.Axes.RealFrame
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (F₁ : CliffordAlgebra (form (Fin n)) →ₐ[ℂ] End ℂ V)
  (F₂ : CliffordAlgebra (form (Fin c)) →ₐ[ℂ] End ℂ W)
  (ε δ : ℂ)

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
local notation "U" => (spinRow F₁ ε) ⊗[ℂ] (spinRow F₂ δ)
local notation "ρ" => signatureSpinAction P hθ f F₁ F₂ ε δ

theorem signatureSpin_simple (h₁ : FullEvenAction F₁ ε) (h₂ : FullEvenAction F₂ δ)
    (hn : Nontrivial (U)) :
    letI := LieRingModule.compLieHom (U) (ρ)
    letI := LieModule.compLieHom (U) (ρ)
    LieModule.IsIrreducible ℂ P.k (U) := by
  letI := hn
  exact simple_pair_of_planes (ρ) (generate_row F₁ ε h₁) (generate_row F₂ δ h₂)
    (signatureCompactPlane P hθ f) (signatureSpinAction_plane P hθ f F₁ F₂ ε δ)

theorem signatureDualSpin_simple (h₁ : FullEvenAction F₁ ε) (h₂ : FullEvenAction F₂ δ)
    {l : Dual ℂ (U)} (hl : l ≠ 0) :
    letI := LieRingModule.compLieHom (Dual ℂ (U)) (oppositeDual (ρ))
    letI := LieModule.compLieHom (Dual ℂ (U)) (oppositeDual (ρ))
    LieModule.IsIrreducible ℂ P.k (Dual ℂ (U)) := by
  have hn : Nontrivial (U) := by
    by_contra! hs
    apply hl
    exact LinearMap.ext fun v ↦ by rw [Subsingleton.elim v 0,map_zero,map_zero]
  letI := LieRingModule.compLieHom (U) (ρ)
  letI := LieModule.compLieHom (U) (ρ)
  letI : LieModule.IsIrreducible ℂ P.k (U) :=
    signatureSpin_simple P hθ f F₁ F₂ ε δ h₁ h₂ hn
  exact SectionFive.dual_lie_irreducible (k := ℂ) (g := P.k) (V := U)

variable [P.pairCoordinates.Presentation] (D : CompactWeightData P)

def SpinDualHighest (χ : Dual ℂ D.h) : Prop :=
  ∃ l : Dual ℂ (U), l ≠ 0 ∧
    (∀ y : D.h, oppositeDual (ρ) y.val l = χ y • l) ∧
      ∀ y : positiveRootSubalgebra D.h D.positiveElement, oppositeDual (ρ) y.val l = 0

theorem signature_spin_of_highest (h₁ : FullEvenAction F₁ ε) (h₂ : FullEvenAction F₂ δ)
    (hN : D.HasKillingNorm) (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
    (hc : ∀ x : ℂ ⊗[ℝ] A, x*x = x → x = 0 ∨ x = 1)
    {μ : CompactType A} {χ : Dual ℂ D.h} (hμ : D.IsHighestWeight μ χ)
    (hχ : SpinDualHighest P hθ f F₁ F₂ ε δ D χ) :
    DualPlaneType (signaturePlane P hθ f) μ.action
      ((firstRow c F₁ ε).tprod (secondRow n F₂ δ)) := by
  obtain ⟨l,hl,h₀,hp⟩ := hχ
  have hi := P.compactType_lieIrreducible_of_connected hA (P.compactTypeGKModule hA μ)
    hc (P.compactTypeGKModule_irreducible hA μ)
  obtain ⟨e,he⟩ := D.compact_equiv_of_highest hN
    (P.compactRationalAction μ.action) (oppositeDual (ρ)) hi
    (signatureDualSpin_simple P hθ f F₁ F₂ ε δ h₁ h₂ hl)
    χ hμ ⟨l,hl,h₀,hp⟩
  exact signature_spin_type P hθ f F₁ F₂ ε δ μ.action e he

end ClassicalFPP.SectionSix
