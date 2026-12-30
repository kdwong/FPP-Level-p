import AlgebraicFPP.SphericalCompactPicture
import ClassicalFPP.SectionNineOrdering

/-! Normalized intertwining integrals on successive pairs of coordinates. -/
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

/-- Existence of a reduced composition for each permutation only requires
the simple operators at descents. -/
theorem exists_reduced (h : ∀ σ i, Falls σ i → Nonempty (D.Simple σ i)) :
    ∀ σ : S, ∃ b, D.Reduced σ b := by
  apply permutation_induction
  · exact ⟨_,.first⟩
  rintro σ i hi ⟨b,hb⟩
  obtain ⟨a⟩ := h σ i hi
  exact ⟨_,.step i hi hb a⟩

namespace CompactPicture
variable {D : SphericalInduction R τ ν d} (E : D.CompactPicture)

/-- The simple intertwining integral acts as the identity on coefficients
which are fixed under left translation by the subgroup of integration. -/
def simpleOfIntegral (σ : S) (i : Fin n)
    (f : D.principal (exchange σ i) ⟶ D.principal σ)
    {L : Type*} (u : L → R.K) (J : (L → ℂ) → ℂ)
    (hconst : ∀ z, J (fun _ ↦ z) = z)
    (havg : ∀ x k, R.point k (E.embed σ (GK.linear f x)) =
      J (fun a ↦ R.point (u a * k) (E.embed (exchange σ i) x)))
    (hdiag : ∀ a (v : Diagonal n), v.val i.castSucc = v.val i.succ →
      ∀ w, E.diagonal v (R.action τ.action (u a) w) = E.diagonal v w) :
    D.Simple σ i where
  map := f
  normalized := by
    apply E.injective σ
    apply R.separates
    intro p
    obtain ⟨k,rfl⟩ := R.point_surjective p
    rw [havg]
    simp only [E.constant,map_one,hconst]
  invariant v hv w := by
    apply E.injective σ
    apply R.separates
    intro p
    obtain ⟨k,rfl⟩ := R.point_surjective p
    rw [havg,E.evaluate,← hconst (E.diagonal v (R.action τ.action k w))]
    apply congrArg J
    funext a
    rw [E.evaluate,map_mul]
    exact hdiag a v hv _

end CompactPicture
end SphericalInduction
end SectionNine
end ClassicalFPP
