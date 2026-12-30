import SharedGK.Modules.Basic
import AlgebraicFPP.DefiniteRationalColumns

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
/-- Restrict a rational action to a definite block after a change of
coordinates. It suffices to identify each matrix entry on that block. -/
theorem definite_columns_of_entries [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
    (hp : HasSignatureAction P) (hB : AlgebraicPointsSeparate B)
    (hc : ∀ x : B, x*x = x → x = 0 ∨ x = 1)
    (r : (ℂ ⊗[ℝ] A₀) →ₐc[ℂ] B)
    (X : 𝔩 → 𝔤) (hi : ∀ t, X t = P.inclusion (coordinateTangentMap r t))
    {m n : ℕ} {S : Set (Idx)} {D : (Idx) → ℂ} {j : Fin m → (Idx)}
    (E : PairedLevel (opp) S D (1 : ℂ) j)
    (hD : ∀ t, ⁅((φ) (X t)).val,diagonal D⁆ = 0)
    (Y : 𝔩 → Matrix (Fin m) (Fin m) ℂ)
    (hY : ∀ t i k, Y t i k = rescale (w₀) ((φ) (X t)).val (j i) (j k))
    (u : Fin n → Fin m) (hu : Function.Injective u)
    (b' : Bool) (hb : ∀ i, i ∈ Set.range u ↔ ((c₀) ∘ j) i = b') :
    RationalMatrixDifferential (B := B) (fun t ↦ (Y t).submatrix u u) := by
  have e : (fun t ↦ (Y t).submatrix u u) =
      (fun t ↦ rescale ((w₀) ∘ j ∘ u) (((φ) (X t)).val.submatrix (j ∘ u) (j ∘ u))) := by
    funext t
    ext i k
    exact hY t (u i) (u k)
  rw [e]
  exact definite_rational_columns P hθ hp hB hc r X hi E hD u hu b' hb

end ClassicalFPP.SectionSix
