import SharedGK.Modules.Basic
import AlgebraicFPP.DefiniteColumnEntries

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
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]

open IsotropicRescaling SectionFour Matrix

local notation "Idx" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "opp" => orthogonalCompactOpposite (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "φ" => signaturePairedComplexificationEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "𝔤" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "c₀" => orthogonalRowColor (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "w₀" => signatureLength (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "𝔩" => AlgebraicGroupLieAlgebra ℂ B


include hθ in
/-- The restriction of the defining action to any definite colour
subspace of a paired block is rational for the indicated compact group. -/
theorem definite_block_action (hp : HasSignatureAction P)
    (hc : ∀ x : B, x*x = x → x = 0 ∨ x = 1)
    (r : (ℂ ⊗[ℝ] A₀) →ₐc[ℂ] B)
    {m : ℕ} {S : Set (Idx)} {D : (Idx) → ℂ} {j : Fin m → (Idx)}
    (E : PairedLevel (opp) S D (1 : ℂ) j)
    (L : LieSubalgebra ℂ (𝔤))
    (hD : ∀ t : L, ⁅((φ) t.val).val,diagonal D⁆ = 0)
    (Y : L → Matrix (Fin m) (Fin m) ℂ)
    (hY : ∀ (t : L) i k, Y t i k = rescale (w₀) ((φ) t.val).val (j i) (j k))
    (M : GKCoordinates B L) [R' : M.Presentation]
    (hi : ∀ t, (M.inclusion t).val = P.inclusion (coordinateTangentMap r t))
    {n : ℕ} (u : Fin n → Fin m) (hu : Function.Injective u)
    (b' : Bool) (hb : ∀ i, i ∈ Set.range u ↔ ((c₀) ∘ j) i = b') :
    RationalMatrixDifferential (B := B) (fun t ↦ (Y (M.inclusion t)).submatrix u u) := by
  haveI : FiniteDimensional ℂ (𝔩) :=
    FiniteDimensional.of_injective M.inclusion.toLinearMap R'.injective
  exact definite_columns_of_entries P hθ hp R'.separates hc r (fun t ↦ (M.inclusion t).val)
    hi E (fun t ↦ hD (M.inclusion t)) (fun t ↦ Y (M.inclusion t))
    (fun t ↦ hY (M.inclusion t)) u hu b' hb

end ClassicalFPP.SectionSix
