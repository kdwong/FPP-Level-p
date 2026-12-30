import SharedGK.Modules.Basic
import AlgebraicFPP.OrthogonalTailEntries
import AlgebraicFPP.SpinTorusRestriction
import AlgebraicFPP.OrthogonalPlaneCartan
import AlgebraicFPP.OrthogonalCutSummands

/-! The spin torus on the retained orthogonal factor has the prescribed common rotation. -/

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
open CompactFactor TauCeti.Comodule Langlands.LinearAlgebraicGroups
attribute [local instance 100] LieRing.ofAssociativeRing

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
local notation "φ" => signaturePairedComplexificationEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)

variable {r t : ℕ} (hr : r ≤ a) (ht : t ≤ b)
  {A₁ : Type} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t))]
  (P₁ : CartanPair A₁ (SignatureRealLieAlgebra (Fin ε) (Fin r) (Fin δ) (Fin t)))
open SectionSeven
local notation "ψ" => signaturePairedComplexificationEquiv (Fin ε) (Fin r) (Fin δ) (Fin t)
local notation "J₁" => OrthogonalCompactIndex (Fin ε) (Fin r) (Fin δ) (Fin t)
local notation "j₀" => tailAxes (ε := ε) (δ := δ) hr ht
local notation "B" => ℂ ⊗[ℝ] A₁
local notation "𝔨₁" => AlgebraicGroupLieAlgebra ℂ (B)
open SectionEight
variable [P.pairCoordinates.Presentation] [P₁.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)
  (hθ₁ : P₁.theta = signatureRealCartan (Fin ε) (Fin r) (Fin δ) (Fin t))
  (D₁ : CompactWeightData P₁)
  (hD₁ : D₁.h = signatureStandardCompactCartan (Fin ε) (Fin r) (Fin δ) (Fin t) P₁)

local notation "q₀" => signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD
local notation "q₁" => signatureChosenCompactCartanEquiv (Fin ε) (Fin r) (Fin δ) (Fin t) P₁ D₁ hθ₁ hD₁
local notation "b₀" => Basis.ofEquivFun (q₀)
local notation "b₁" => Basis.ofEquivFun (q₁)
local notation "dc₀" => @signatureCartanDiagonalCoordinate (Fin ε) (Fin a) (Fin δ) (Fin b)

private theorem coordinate_basis_single {I V : Type} [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module ℂ V] (q : V ≃ₗ[ℂ] (I → ℂ)) (i : I) :
    q (Basis.ofEquivFun q i) = Pi.single i 1 := by
  rw [Basis.coe_ofEquivFun, q.apply_symm_apply]

theorem signature_axis_diagonal (i : Fin a ⊕ Fin b) :
    ((φ) ((b₀) i).val.val).val = Matrix.diagonal ((dc₀) (Pi.single i 1)) := by
  have hh := signatureChosenCompactCartanEquiv_matrix (Fin ε) (Fin a) (Fin δ) (Fin b)
    P hθ D hD ((b₀) i)
  change ((φ) ((b₀) i).val.val).val = Matrix.diagonal ((dc₀) ((q₀) ((b₀) i))) at hh
  exact hh.trans (congrArg (fun v ↦ Matrix.diagonal ((dc₀) v))
    (coordinate_basis_single (q₀) i))

theorem signature_torus_on_tail
    (R : SpinTorus D (b₀)) (π : (ℂ ⊗[ℝ] A₀) →ₐc[ℂ] (B)) (hπ : Function.Surjective π)
    (hs : ∀ Y : 𝔨₁, Supported (Set.range (j₀))
      ((φ) (P.inclusion (coordinateTangentMap π Y))).val)
    (hi : ∀ Y : 𝔨₁, ((φ) (P.inclusion (coordinateTangentMap π Y))).val.submatrix (j₀) (j₀) =
      ((ψ) (P₁.inclusion Y)).val) : Nonempty (SpinTorus D₁ (b₁)) := by
  apply R.on_subgroup (tailSlots hr ht) π hπ
  intro i
  apply P.injective_inclusion
  rw [P.compactTangentEquiv_inclusion]
  apply (φ).injective
  apply Subtype.ext
  let Y := P₁.compactTangentEquiv ((b₁) i)
  have h : ExtendsBlock (j₀) ((ψ) (P₁.inclusion Y)).val
      ((φ) (P.inclusion (coordinateTangentMap π Y))).val :=
    ⟨fun k l ↦ congrArg (fun M : Matrix (J₁) (J₁) ℂ ↦ M k l) (hi Y),hs Y⟩
  apply h.unique
  dsimp only [Y]
  change ExtendsBlock (j₀) ((ψ) (P₁.inclusion (P₁.compactTangentEquiv ((b₁) i)))).val
    ((φ) ((b₀) (tailSlots hr ht i)).val.val).val
  rw [P₁.compactTangentEquiv_inclusion,signature_axis_diagonal P hθ D hD,
    signature_axis_diagonal P₁ hθ₁ D₁ hD₁]
  exact tailSlots_extends hr ht i

end ClassicalFPP.SectionSix
