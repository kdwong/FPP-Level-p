import AlgebraicFPP.SphericalParabolicCorrection
import AlgebraicFPP.SphericalBlockFunctional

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


open CompactHecke

include hB hκ in
/-- The normalized functional for an adjacent exchange. The compact
subgroup acts through the adjoint representation, and the two dual bases
of the off-diagonal block are paired by the normalized trace. -/
theorem matrix_integral [Nonempty ι]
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
    (he : ∀ C : Mat, ∑ j, (Matrix.trace (C*G j) / (Fintype.card T : ℂ)) • E j = C)
    (htg : ∀ p j, let X := W (R.pair.adjoint (κ p) H)
                  Matrix.trace (X.toBlocks₁₂ * G j) = Matrix.trace (E j * X.toBlocks₂₁))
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
    (Λ : Module.Dual ℂ B) (h1 : Λ 1 = 1) (hΛ : IsLeftIntegral (toConv Λ))
    (hR : ∀ t : Pts, ∀ b, Λ (atPoint t.ofConv (inferInstance : TauCeti.Comodule ℂ B B) b) = Λ b)
    (hM : ∀ g ∈ M, ∃ t : Pts,
      (∀ p : Pts, (p*t).ofConv (polarFunction u P W H) = p.ofConv (polarFunction u P W H)) ∧
      ∀ p : Pts, ∃ m ∈ M, κ p.ofConv * g = m * κ (p*t).ofConv)
    (τ : CompactType A) (b : (Fin τ.dim → ℂ) →ₗ[ℂ] (I → ℂ))
    (hblock : ∀ p, PreservesComplement R τ b i (κ p))
    (hν : Antitone ν) (hi : Falls σ i)
    (hF : ∀ (U : q) v, F.value (X.lieAction U.val v) =
      normalizedExponent (Fintype.card ι) ν (exchange σ i) (a U.val) * F.value v) :
    HasBlockFunctional F τ b i q (fun Z ↦ normalizedExponent (Fintype.card ι) ν σ (a Z.val)) := by
  have hb (p : B →ₐ[ℂ] ℂ) :
      ∑ j, transverse (E j) (W (R.pair.adjoint (κ p) H)) • E j =
        (W (R.pair.adjoint (κ p) H)).toBlocks₁₂ :=
    transverse_sum E G _ he (htg p)
  have ht' (p : B →ₐ[ℂ] ℂ) :
      Matrix.trace (W (R.pair.adjoint (κ p) H)).toBlocks₂₂ =
        -Matrix.trace (W (R.pair.adjoint (κ p) H)).toBlocks₁₁ := by
    rw [hl p,hu p,Matrix.trace_smul,Matrix.trace_smul,neg_smul]
  have hD (j : ι) := polarFunction_rotation hB u κ hκ W H (E j) (G j) (D j)
    (hd j) (fun p ↦ htg p j)
  have hc (j : ι) := transverseFunction_rotation hB u κ hκ W H (E j) (G j) (D j)
    (hd j) (hinv j) (hinv' j) ht'
  have hrs := polarExponent_regular (d := (Fintype.card ι : ℝ)) (by positivity) hν hi
  exact F.block_functional hB u κ hκ τ b i hblock q
    (fun U ↦ normalizedExponent (Fintype.card ι) ν (exchange σ i) (a U.val)) _
    hF Λ h1 hΛ (polarFunction u P W H) D (fun j ↦ transverseFunction u P W H (E j))
    hD (transverseFunction_squares hB u κ hκ W H E hb hu hx) hc hR hM hrs D
    (parabolic_correction hB u κ hκ W H E G D hd hinv hinv' hf hw q r hq hr a ha ν σ i
      hs ht h₁ h₂ hsub hb hu hl hx hy hp hD)

end CompactInduction
end SectionNine
end ClassicalFPP
