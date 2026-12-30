import AlgebraicFPP.SphericalFunctional
import AlgebraicFPP.SphericalSeries
import AlgebraicFPP.SphericalSimpleIntegral

/-! Rank-one operators for the spherical series. -/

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

/-- The compact points that preserve all diagonal entries outside the
adjacent pair indexed by `i`. -/
def PreservesComplement (R : P.Presentation) (τ : CompactType A)
    (a : (Fin τ.dim → ℂ) →ₗ[ℂ] (I → ℂ)) (i : Fin n) (k : R.K) : Prop :=
  ∀ j, j ≠ i.castSucc → j ≠ i.succ → ∀ w,
    a (R.action τ.action k w) j = a w j

/-- A normalized functional of the exchanged inducing character,
supported on the indicated rank-one block. -/
def HasBlockFunctional {M : Subgroup R.K} {Y : GK.{0} R.pair}
    (G : CompactInduction R M Y) (τ : CompactType A)
    (a : (Fin τ.dim → ℂ) →ₗ[ℂ] (I → ℂ)) (i : Fin n)
    (q : LieSubalgebra ℂ l) (χ : q → ℂ) : Prop :=
  ∃ φ : Module.Dual ℂ Y.V, φ G.spherical = 1 ∧
    (∀ m ∈ M, ∀ w, φ (Y.compactAction m w) = φ w) ∧
    (∀ (U : q) w, φ (Y.lieAction U.val w) = χ U * φ w) ∧
    ∀ w, (∀ k, PreservesComplement R τ a i k → R.point k (G.embed w) = 0) → φ w = 0

/-- The block functional determines a normalized integral operator on
the whole induced representation. -/
theorem rankOne_operator
    {M : Subgroup R.K} (V : S → GK.{0} R.pair)
    (F : ∀ σ, CompactInduction R M (V σ))
    (a : (Fin τ.dim → ℂ) →ₗ[ℂ] (I → ℂ))
    (ha : ∀ w, ∑ j, a w j = 0)
    (hm : ∀ m ∈ M, ∀ w, a (R.action τ.action m w) = a w)
    (q : LieSubalgebra ℂ l) (δ : q → I → ℂ)
    (he : ∀ σ (Z : q) x, (F σ).value ((V σ).lieAction Z.val x) =
      normalizedExponent d ν σ (δ Z) * (F σ).value x)
    (D : (Fin τ.dim → ℂ) → l)
    (hD : ∀ k w, R.pair.adjoint k (D w) = D (R.action τ.action k w))
    (b : (Fin τ.dim → ℂ) → q) (hb : ∀ w, δ (b w) = a w)
    (hk : ∀ w, ∃ Y : R.pair.group.Lie, D w = (b w).val + R.pair.embedding Y)
    (hdiag : ∀ v : Diagonal n, ∃ w, ∀ j, a w j = (v.val j : ℂ))
    (hspan : ∀ Z : l, ∃ U : q, ∃ k : R.pair.group.Lie, Z = U.val + R.pair.embedding k)
    (σ : S) (i : Fin n) (h : HasBlockFunctional (F (exchange σ i)) τ a i q (fun U ↦ normalizedExponent d ν σ (δ U))) :
    Nonempty ((SphericalInduction.functionPicture V F a ha hm q δ he D hD b hb hk hdiag).RankOneIntegral σ i) := by
  obtain ⟨φ,h1,hm',hφ,hs⟩ := h
  let L := {k : R.K // PreservesComplement R τ a i k}
  let u : L → R.K := fun k ↦ k.val
  obtain ⟨f,J,hJ,hf⟩ := (F σ).rank_map (F (exchange σ i)) u hspan
    (fun U ↦ normalizedExponent d ν σ (δ U)) (he σ) φ hm' hφ h1
    (fun w hw ↦ hs w fun k hk ↦ hw ⟨k,hk⟩)
  refine ⟨⟨f,L,u,J,hJ,hf,?_⟩⟩
  intro k j h₁ h₂ w
  change traceFunctional a (diagonalUnit j) (R.action τ.action k.val w) =
    traceFunctional a (diagonalUnit j) w
  rw [traceFunctional_unit a ha,traceFunctional_unit a ha]
  exact k.property j h₁ h₂ w

end SectionNine
end ClassicalFPP
