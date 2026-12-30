import AlgebraicFPP.SphericalBlock

/-! Simple intertwiners given by the rank-one compact integral. -/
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

namespace SphericalInduction
open RationalComodule SectionTen WithConv
variable (D : SphericalInduction R τ ν d)
local notation "B₀" => ℂ ⊗[ℝ] A
local notation "σ₀" => Equiv.refl (Fin (n+1))

namespace CompactPicture
variable {D : SphericalInduction R τ ν d} (E : D.CompactPicture)

/-- A normalized intertwiner acting by left integration on the compact
realization, with support in the block of the two indicated coordinates.
Only the unaffected matrix entries are specified. -/
structure RankOneIntegral (σ : S) (i : Fin n) where
  map : D.principal (exchange σ i) ⟶ D.principal σ
  L : Type
  point : L → R.K
  average : (L → ℂ) → ℂ
  normalized : ∀ z, average (fun _ ↦ z) = z
  formula : ∀ x k, R.point k (E.embed σ (GK.linear map x)) =
    average (fun a ↦ R.point (point a * k) (E.embed (exchange σ i) x))
  block : ∀ a j, j ≠ i.castSucc → j ≠ i.succ → ∀ w,
    E.diagonal (diagonalUnit j) (R.action τ.action (point a) w) =
      E.diagonal (diagonalUnit j) w

theorem has_simple (σ : S) (i : Fin n) (h : Nonempty (E.RankOneIntegral σ i)) :
    Nonempty (D.Simple σ i) := by
  obtain ⟨f⟩ := h
  exact ⟨E.simpleOfIntegral σ i f.map f.point f.average f.normalized f.formula
    (fun a ↦ E.diagonal_block i (f.point a) (f.block a))⟩

end CompactPicture
end SphericalInduction
end SectionNine
end ClassicalFPP
