import AlgebraicFPP.SphericalTriangularCorrection
import AlgebraicFPP.SphericalDivergence

noncomputable section
open scoped Classical TensorProduct
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV SectionNine

variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) l} {R : P.Presentation}
  {n : ℕ} {ν : Fin (n+1) → ℝ} {d : ℝ} {τ : CompactType A}

namespace SectionNine
open Descent

local notation "I" => Fin (n+1)
local notation "S" => Equiv.Perm I

namespace CompactInduction
open RationalComodule WithConv
variable {M : Subgroup R.K} {X : GK.{0} R.pair} (F : CompactInduction R M X)
local notation "B₀" => ℂ ⊗[ℝ] A

open TauCeti.Comodule Langlands.LinearAlgebraicGroups

open SphericalMoments
variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (hB : AlgebraicPointsSeparate B) (u : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B)
  (κ : (B →ₐ[ℂ] ℂ) → R.K) (hκ : ∀ (p : B →ₐ[ℂ] ℂ) f, p (u f) = R.point (κ p) f)
local notation "Pts" => WithConv (B →ₐ[ℂ] ℂ)

variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T] {ι : Type} [Fintype ι]
local notation "Mat" => Matrix T T ℂ
local notation "Big" => Matrix (T ⊕ T) (T ⊕ T) ℂ


include hB hκ in
/-- The parabolic part of a translated vector has the required shifted
character after integration by parts on the active compact subgroup. -/
theorem parabolic_correction
    (W : l →ₗ[ℂ] Big) (H : l) (E G : ι → Mat)
    (D : ι → AlgebraicGroupLieAlgebra ℂ B)
    (hd : ∀ j Y, W ⁅P.inclusion (coordinateTangentMap u (D j)), Y⁆ =
      generator (E j) (G j) * W Y - W Y * generator (E j) (G j))
    (hinv : ∀ j, E j*G j=1) (hinv' : ∀ j, G j*E j=1)
    (hf : ∀ C : Mat, ∑ j, (Matrix.trace (E j*C) / (Fintype.card T : ℂ)) • G j = C)
    (hw : ∀ j, W (P.inclusion (coordinateTangentMap u (D j))) = generator (E j) (G j))
    (q r : LieSubalgebra ℂ l) (hq : ∀ Y ∈ r, (W Y).toBlocks₂₁ = 0 → Y ∈ q)
    (hr : ∀ j, P.inclusion (coordinateTangentMap u (D j)) ∈ r)
    (a : l →ₗ[ℂ] (I → ℂ)) (ha : ∀ j, a (P.inclusion (coordinateTangentMap u (D j))) = 0)
    (ν : I → ℝ) (σ : S) (i : Fin n)
    (hs : ∀ (Z : q) p j, j ≠ i.castSucc → j ≠ i.succ →
      a (R.pair.adjoint (κ p) Z.val) j = a Z.val j)
    (ht : ∀ (Z : q) p, a (R.pair.adjoint (κ p) Z.val) i.castSucc +
      a (R.pair.adjoint (κ p) Z.val) i.succ = a Z.val i.castSucc + a Z.val i.succ)
    (h₁ : ∀ Y ∈ r, Matrix.trace (W Y).toBlocks₁₁ / (Fintype.card T : ℂ) = a Y i.castSucc)
    (h₂ : ∀ Y ∈ r, Matrix.trace (W Y).toBlocks₂₂ / (Fintype.card T : ℂ) = a Y i.succ)
    (hsub : ∀ (Z : q) p, R.pair.adjoint (κ p) Z.val ∈ r)
    (hb : ∀ p, let X := W (R.pair.adjoint (κ p) H)
               ∑ j, transverse (E j) X • E j = X.toBlocks₁₂)
    (hu : ∀ p, let X := W (R.pair.adjoint (κ p) H)
               X.toBlocks₁₁ = height X • (1 : Mat))
    (hl : ∀ p, let X := W (R.pair.adjoint (κ p) H)
               X.toBlocks₂₂ = -height X • (1 : Mat))
    (hx : ∀ p, let X := W (R.pair.adjoint (κ p) H)
               X * X = 1)
    (hy : ∀ (Z : q) p, let X := W (R.pair.adjoint (κ p) H)
                       let Y := W (R.pair.adjoint (κ p) Z.val)
                       X * (X*Y-Y*X) - (X*Y-Y*X) * X = (X*Y-Y*X) + (X*Y-Y*X))
    (hp : ∀ (Z : q) p, let X := W (R.pair.adjoint (κ p) H)
                       let Y := W (R.pair.adjoint (κ p) Z.val)
                       Matrix.trace (Y*X) + Matrix.trace Y =
                         2 * (Fintype.card T : ℂ) * a Z.val i.castSucc)
    (hD : ∀ j, compactLeftDifferential (D j) (polarFunction u P W H) =
      -transverseFunction u P W H (E j))
    (Z : q) :
    ∃ β : ι → B, ∃ t : B,
      (∑ j, β j * compactLeftDifferential (D j) (polarFunction u P W H) =
        polarFunction u P W H * t) ∧
      ∀ p : B →ₐ[ℂ] ℂ, ∃ U : q, R.pair.adjoint (κ p) Z.val =
        U.val + ∑ j, p (β j) • P.inclusion (coordinateTangentMap u (D j)) ∧
        normalizedExponent (Fintype.card ι) ν (exchange σ i) (a U.val) =
          p (normalizedExponent (Fintype.card ι) ν σ (a Z.val) • (1 : B) +
            (∑ j, compactLeftDifferential (D j) (β j)) +
            (polarExponent (Fintype.card ι) ν σ i : ℂ) • t) := by
  refine ⟨fun j ↦ lowerFunction u P W Z.val (E j),polarLog u P W Z.val (a Z.val i.castSucc),?_,?_⟩
  · exact polarLog_identity hB u κ hκ W H Z.val _ E D hD fun p ↦
      ⟨hb p,hu p,hl p,hx p,hy Z p,hp Z p⟩
  intro p
  obtain ⟨U,hU,he⟩ := regular_correction u κ hκ W E G D hf hw q r hq hr a ha Z.val p (hsub Z p)
  refine ⟨U,hU,?_⟩
  rw [he]
  exact lowerFunction_character u κ hκ W Z.val E G D hd hinv hinv' p ν σ i _ _
    (hs Z p) (ht Z p) (h₁ _ (hsub Z p)) (h₂ _ (hsub Z p))

end CompactInduction
end SectionNine
end ClassicalFPP
