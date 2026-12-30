import AlgebraicFPP.SphericalInduction
import AlgebraicFPP.DiagonalTrace

/-! The normalized compact pairing on the two opposite principal series. -/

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
variable (D : SphericalInduction R τ ν d)

/-- Pairings between the opposite principal series. -/
abbrev Opposite :=
  (D.principal Fin.revPerm).V →ₗ⋆[ℂ] (D.principal (Equiv.refl _)).V →ₗ[ℂ] ℂ

/-- The contribution of a single vector in the compact representation. -/
def coefficientForm (B : D.Opposite) (w : Fin τ.dim → ℂ) :
    LinearMap.BilinForm ℝ (Diagonal n) where
  toFun u :=
    { toFun := fun v ↦
        (B (D.coefficients Fin.revPerm u w) (D.coefficients (Equiv.refl _) v w)).re
      map_add' := fun v v' ↦ by rw [D.add,map_add,Complex.add_re]
      map_smul' := fun a v ↦ by
        rw [D.real,map_smul]
        simp [Complex.mul_re] }
  map_add' u u' := by
    apply LinearMap.ext
    intro v
    simp only [LinearMap.add_apply,LinearMap.coe_mk,AddHom.coe_mk,D.add,map_add,Complex.add_re]
  map_smul' a u := by
    apply LinearMap.ext
    intro v
    change (B (D.coefficients Fin.revPerm (a • u) w) (D.coefficients (Equiv.refl _) v w)).re =
      a * (B (D.coefficients Fin.revPerm u w) (D.coefficients (Equiv.refl _) v w)).re
    rw [D.real,map_smulₛₗ,LinearMap.smul_apply,smul_eq_mul]
    simp [Complex.mul_re]

/-- The pairing on the multiplicity space obtained by tracing over
the compact representation. -/
def compactTrace (B : D.Opposite) : LinearMap.BilinForm ℝ (Diagonal n) :=
  ∑ j : Fin τ.dim, D.coefficientForm B (Pi.single j 1)

theorem compactTrace_apply (B : D.Opposite) (u v : Diagonal n) :
    D.compactTrace B u v = ∑ j : Fin τ.dim,
      (B (D.coefficients Fin.revPerm u (Pi.single j 1))
        (D.coefficients (Equiv.refl _) v (Pi.single j 1))).re := by
  simp only [compactTrace,LinearMap.sum_apply]
  rfl

/-- Positivity on the compact picture suffices. Only injectivity on
traceless diagonals is used. -/
theorem compactTrace_pos (B : D.Opposite)
    (hB : ∀ (u : Diagonal n) w,
      0 ≤ (B (D.coefficients Fin.revPerm u w) (D.coefficients (Equiv.refl _) u w)).re)
    (hsep : ∀ u : Diagonal n, u ≠ 0 → ∃ j : Fin τ.dim,
      0 < (B (D.coefficients Fin.revPerm u (Pi.single j 1))
        (D.coefficients (Equiv.refl _) u (Pi.single j 1))).re)
    (u : Diagonal n) (hu : u ≠ 0) : 0 < D.compactTrace B u u := by
  rw [compactTrace_apply]
  obtain ⟨j,hj⟩ := hsep u hu
  exact Finset.sum_pos' (fun j _ ↦ hB _ _) ⟨j,Finset.mem_univ _,hj⟩

/-- The trace is proportional to the standard trace form as soon as the
compact pairing is preserved by the simultaneous right translations
carrying the diagonal matrix units to their permutations. -/
theorem compactTrace_scalar (B : D.Opposite)
    (hs : ∀ (a c i j : I) (w : Fin τ.dim → ℂ),
      B (D.coefficients Fin.revPerm (diagonalUnit (Equiv.swap a c i)) w)
        (D.coefficients (Equiv.refl _) (diagonalUnit (Equiv.swap a c j)) w) =
      B (D.coefficients Fin.revPerm (diagonalUnit i) w)
        (D.coefficients (Equiv.refl _) (diagonalUnit j) w))
    (hp : ∀ v, v ≠ 0 → 0 < D.compactTrace B v v) :
    ∃ t : ℝ, 0 < t ∧ ∀ u v, D.compactTrace B u v = t * traceForm n u v := by
  refine diagonal_trace (D.compactTrace B) ?_ hp
  intro a c i j
  simp only [compactTrace_apply,hs]

end SphericalInduction
end SectionNine
end ClassicalFPP
