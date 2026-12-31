import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneHighestRows
import AlgebraicFPP.PlaneRestrictedOdd
import AlgebraicFPP.PlaneRowGenerators

/-! Tensor coordinates for the two compact actions, including all infinitesimal rotations. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 610000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open SpinClifford TwoRows
attribute [local instance 100] LieRing.ofAssociativeRing

variable {r b : ℕ} {g I J V : Type} [LieRing g] [LieAlgebra ℂ g] [Fintype J]
  [AddCommGroup V] [Module ℂ V]
  (d : g →ₗ⁅ℂ⁆ End ℂ V) (N : I → I → g) (K : J → J → g) (E : Fin r → g)
  (l : Fin r → ℕ)

/-- Tensor coordinates of a compact type, with the cyclic subspaces
of a single highest vector for its two compact row algebras. -/
structure CompactFactors where
  u : V
  rows : TwoRows (operators d N) (operators d K)
  p : TopProjection (operators d N) u
  q : TopProjection (operators d K) u
  row : EvenRow l (⟨u,self_mem (operators d N) u⟩ : cyclic (operators d N) u)
  H : Fin r → End ℂ (cyclic (operators d N) u)
  torus : row.HasTorus H
  Φ : CliffordAlgebra (form J) →ₐ[ℂ] End ℂ (cyclic (operators d K) u)
  mem : ∀ i, d (E i) ∈ operators d N
  even : ∀ i (v : cyclic (operators d N) u), d (E i) v.val = (-Complex.I/2) • (H i v).val
  spin : ∀ a b, a ≠ b → ∀ v : cyclic (operators d K) u, d (K a b) v.val = (planeJ Φ a b v).val

namespace CompactFactors
variable {d N K E l}
  {T : Fin r → End ℂ V} {S : Fin b → End ℂ V} {β : Fin b → ℂ}

theorem of_highest {u : V}
    (h : HighestRows (operators d N) (operators d K) u T S l β)
    (he : ∀ i, T i = (2*Complex.I : ℂ) • d (E i))
    (hΦ : ∃ Φ : CliffordAlgebra (form J) →ₐ[ℂ] End ℂ (cyclic (operators d K) u),
      ∀ a b, a ≠ b → ∀ v : cyclic (operators d K) u, d (K a b) v.val = (planeJ Φ a b v).val) :
    Nonempty (CompactFactors d N K E l) := by
  obtain ⟨Φ,hΦ⟩ := hΦ
  obtain ⟨U,hU⟩ := h.row
  refine ⟨⟨u,h.rows,h.left_top.some,h.right_top.some,U,_,hU,Φ,?_,?_,hΦ⟩⟩
  · intro i
    have hm := h.first i
    rw [he] at hm
    have h0 : 2 * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    simpa only [inv_smul_smul₀ h0] using (operators d N).smul_mem hm (2*Complex.I)⁻¹
  intro i v
  change d (E i) v.val = (-Complex.I/2) • T i v.val
  rw [he,LinearMap.smul_apply,smul_smul,show -Complex.I / 2 * (2 * Complex.I) = 1 by
    linear_combination - Complex.I_mul_I, one_smul]

variable (F : CompactFactors d N K E l)
abbrev first := cyclic (operators d N) F.u
abbrev second := cyclic (operators d K) F.u
abbrev basis := multiply (operators d N) (operators d K) F.u
theorem nonzero : F.u ≠ 0 := fun he ↦ F.row.nonzero (Subtype.ext he)

theorem product : Function.Bijective (TensorProduct.lift F.basis) :=
  F.rows.bijective F.p F.nonzero

theorem rotate (i : Fin r) (v : F.first) (x : F.second) :
    d (E i) (F.basis v x) = (-Complex.I/2) • F.basis (F.H i v) x := by
  obtain ⟨a,ha,ea⟩ := express x
  have hx := F.rows.mul_right v x ha ea
  have hy := F.rows.mul_right (F.H i v) x ha ea
  rw [hx,hy,F.rows.commute _ (F.mem i) _ ha,F.even,map_smul]

theorem spinor (i j : J) (hij : i ≠ j) (v : F.first) (x : F.second) :
    d (K i j) (F.basis v x) = F.basis v (planeJ F.Φ i j x) := by
  have hm := TwoRows.mem d K i j
  have he : act F.u (⟨d (K i j),hm⟩ : operators d K) x = planeJ F.Φ i j x :=
    Subtype.ext (F.spin i j hij x)
  exact (F.rows.right ⟨_,hm⟩ v x).symm.trans (congrArg (F.basis v) he)

end CompactFactors
end ClassicalFPP.SectionSeven
