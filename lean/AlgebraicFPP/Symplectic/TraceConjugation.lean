import ClassicalFPP.AdjointTrace
import ClassicalFPP.PairHermitianDual

/-! The adjoint trace of a subalgebra stable under a real structure. -/

noncomputable section
open Module
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 510000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.CompactMultiplicity
open private basisConjugation basisConjugation_coordinate from ClassicalFPP.AdjointTrace

/-- Endomorphisms intertwined by an antilinear involution have
complex conjugate traces. -/
theorem trace_semilinear {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (s : V →ₗ⋆[ℂ] V) (hs : Function.Involutive s)
    (A B : Module.End ℂ V) (h : ∀ x, s (A x) = B (s x)) :
    LinearMap.trace ℂ V B = conj (LinearMap.trace ℂ V A) := by
  classical
  let b := Module.finBasis ℂ V
  let c := basisConjugation b
  have hc (x : V) : c (c x) = x := by
    apply b.repr.injective
    ext i
    simp only [c, basisConjugation_coordinate, Complex.conj_conj]
  have hcb (i : Fin (Module.finrank ℂ V)) : c (b i) = b i := by
    apply b.repr.injective
    ext j
    by_cases e : i = j <;> simp [c, basisConjugation_coordinate, e]
  let A' : Module.End ℂ V := c.comp (A.comp c)
  let e : V ≃ₗ[ℂ] V :=
    { (s.comp c : V →ₗ[ℂ] V) with
      invFun := fun x ↦ c (s x)
      left_inv := by intro x; change c (s (s (c x))) = x; rw [hs, hc]
      right_inv := by intro x; change s (c (c (s x))) = x; rw [hc, hs] }
  have he : e.conj A' = B := by
    apply LinearMap.ext
    intro x
    change s (c (c (A (c (c (s x)))))) = B x
    rw [hc, hc, h, hs]
  rw [← he, LinearMap.trace_conj', LinearMap.trace_eq_matrix_trace ℂ b A',
    LinearMap.trace_eq_matrix_trace ℂ b A, Matrix.trace, Matrix.trace, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
  change b.repr (c (A (c (b i)))) i = conj (b.repr (A (b i)) i)
  rw [hcb]
  exact basisConjugation_coordinate b _ i

variable {G : Type*} [LieRing G] [LieAlgebra ℂ G] [FiniteDimensional ℂ G]
    {B : Type*} [CommRing B] [HopfAlgebra ℂ B] {Q : GKCoordinates B G}
    (Γ : PairConjugation Q) (P : LieSubalgebra ℂ G)

/-- On a parabolic defined over the real form, the adjoint trace
commutes with conjugation. -/
theorem trace_parabolic_conjugate (hP : ∀ X ∈ P, Γ.lie X ∈ P) (X Y : P)
    (hXY : Γ.lie X.val = Y.val) :
    LinearMap.trace ℂ P (LieAlgebra.ad ℂ P Y) =
      conj (LinearMap.trace ℂ P (LieAlgebra.ad ℂ P X)) := by
  let s : P →ₗ⋆[ℂ] P :=
    { toFun := fun Z ↦ ⟨Γ.lie Z.val, hP Z.val Z.property⟩
      map_add' := fun Z W ↦ Subtype.ext (map_add Γ.lie Z.val W.val)
      map_smul' := fun z Z ↦ Subtype.ext (Γ.lie.map_smulₛₗ z Z.val) }
  refine trace_semilinear s (fun Z ↦ Subtype.ext (Γ.involutive Z.val)) _ _ ?_
  intro Z
  apply Subtype.ext
  change Γ.lie ⁅X.val, Z.val⁆ = ⁅Y.val, Γ.lie Z.val⁆
  rw [Γ.bracket, hXY]

end ClassicalFPP.CompactMultiplicity
