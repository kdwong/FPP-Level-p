import AlgebraicFPP.Symplectic.TraceSplitting
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Basic

/-! Trace coordinates on a compact complement to a parabolic subalgebra. -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.CompactMultiplicity

variable {G : Type*} [LieRing G] [LieAlgebra ℂ G] [FiniteDimensional ℂ G]
    {B : Type*} [CommRing B] [HopfAlgebra ℂ B]
    (Q : GKCoordinates B G) (P : LieSubalgebra ℂ G)

/-- A decomposition of an element of the ambient Lie algebra into a
parabolic element and a linear combination of compact directions.
The divergence in these directions is the parabolic adjoint trace. -/
structure TraceCoordinates where
  size : ℕ
  tangent : Fin size → AlgebraicGroupLieAlgebra ℂ B
  projection : G →ₗ[ℂ] P
  coefficient : Fin size → G →ₗ[ℂ] ℂ
  decompose : ∀ X, X = (projection X : G) + ∑ i, coefficient i X • Q.inclusion (tangent i)
  trace : ∀ X, ∑ i, coefficient i ⁅Q.inclusion (tangent i), X⁆ =
    LinearMap.trace ℂ P (LieAlgebra.ad ℂ P (projection X))

local notation "K" => Q.inclusion.range

/-- The trace identity follows from an invariant symmetric bilinear
form nondegenerate on both compact Lie subalgebras. -/
theorem traceCoordinates_of_form
    (hspan : P.toSubmodule ⊔ (K).toSubmodule = ⊤)
    (hGtr : ∀ X, LinearMap.trace ℂ G (LieAlgebra.ad ℂ G X) = 0)
    (b : LinearMap.BilinForm ℂ (K)) (hs : b.IsSymm) (hnd : b.Nondegenerate)
    (ha : ∀ X Y Z : K, b ⁅X,Y⁆ Z = -b Y ⁅X,Z⁆)
    (hc : ∀ X : K, X.val ∈ P → (∀ Y : K, Y.val ∈ P → b Y X = 0) → X = 0) :
    Nonempty (TraceCoordinates Q P) := by
  classical
  let u := (K).incl
  let C := (P.comap u).toSubmodule
  have hKtr (X : K) : LinearMap.trace ℂ (K) (LieAlgebra.ad ℂ (K) X) = 0 :=
    trace_eq_zero_of_bilinForm_skew b hnd _ (ha X)
  have hspan' : P.toSubmodule ⊔ u.toLinearMap.range = ⊤ := by
    have h : u.toLinearMap.range = (K).toSubmodule := by
      ext X
      exact ⟨fun ⟨Y, e⟩ ↦ e ▸ Y.property, fun h ↦ ⟨⟨X, h⟩, rfl⟩⟩
    rw [h, hspan]
  let W := b.orthogonal C
  obtain ⟨rP, rW, rC, sW, hG, hK, hP, hW, hC⟩ :=
    exists_parabolicCompactSplittings_of_invariant_form P u Subtype.val_injective
      hspan' b hs hc ha
  let m := Module.finrank ℂ W
  let e := Module.finBasis ℂ W
  let j := u.toLinearMap.comp W.subtype
  choose D hD using (fun i : Fin m ↦ show ∃ D, Q.inclusion D = j (e i) from (e i).val.property)
  refine ⟨⟨m, D, rP, fun i ↦ (e.coord i).comp rW, ?_, ?_⟩⟩
  · intro X
    have h := DFunLike.congr_fun hG X
    change (rP X : G) + j (rW X) = X at h
    have hrepr := congrArg j (e.sum_repr (rW X))
    symm
    simpa only [hD, map_sum, map_smul, LinearMap.comp_apply, Module.Basis.coord_apply] using
      (congrArg ((rP X : G) + ·) hrepr).trans h
  · intro X
    have h := DFunLike.congr_fun hG X
    change (rP X : G) + u (W.subtype (rW X)) = X at h
    have htrace := neg_trace_adjoint_parabolicComplement P u C.subtype W.subtype
      rP rW rC sW hG hK hP hW hGtr hKtr hC (rP X) (rW X)
    rw [h] at htrace
    simp_rw [hD]
    exact (sum_parabolicComplement_bracket_coeff_eq_neg_trace e j rW X).trans htrace

/-- The invariant trace form on a faithful matrix realization is
nondegenerate on every subspace stable under conjugate transpose.
We use this for the compact Lie algebra and its intersection with
the parabolic. -/
theorem traceCoordinates_of_matrix
    (hspan : P.toSubmodule ⊔ (K).toSubmodule = ⊤)
    (hGtr : ∀ X, LinearMap.trace ℂ G (LieAlgebra.ad ℂ G X) = 0)
    {I : Type*} [Fintype I] (F : (K) →ₗ[ℂ] Matrix I I ℂ) (hF : Function.Injective F)
    (hcomm : ∀ X Y, F ⁅X, Y⁆ = F X * F Y - F Y * F X)
    (hstar : ∀ X : K, ∃ Y : K, F Y = (F X)ᴴ ∧ (X.val ∈ P → Y.val ∈ P)) :
    Nonempty (TraceCoordinates Q P) := by
  classical
  let u := (K).incl
  let C := (P.comap u).toSubmodule
  let b : LinearMap.BilinForm ℂ (K) :=
    LinearMap.mk₂ ℂ (fun X Y ↦ Matrix.trace (F X * F Y))
      (by intro X Y Z; rw [map_add, add_mul, Matrix.trace_add])
      (by intro z X Y; rw [map_smul, smul_mul_assoc, Matrix.trace_smul])
      (by intro X Y Z; rw [map_add, mul_add, Matrix.trace_add])
      (by intro z X Y; rw [map_smul, mul_smul_comm, Matrix.trace_smul])
  have hs : b.IsSymm := ⟨fun X Y ↦ Matrix.trace_mul_comm (F X) (F Y)⟩
  have ha (X Y Z : K) : b ⁅X,Y⁆ Z = -b Y ⁅X,Z⁆ := by
    change Matrix.trace (F ⁅X,Y⁆ * F Z) = -Matrix.trace (F Y * F ⁅X,Z⁆)
    rw [hcomm, hcomm, sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_cycle (F Y) (F Z) (F X), neg_sub]
  have hn (X Y : K) (hXY : F Y = (F X)ᴴ) (ht : b Y X = 0) : X = 0 := by
    change Matrix.trace (F Y * F X) = 0 at ht
    rw [hXY] at ht
    exact hF ((Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp ht).trans (map_zero F).symm)
  have hnd : b.Nondegenerate := by
    constructor
    · intro X hX
      obtain ⟨Y, hY, _⟩ := hstar X
      exact hn X Y hY ((hs.eq Y X).trans (hX Y))
    · intro X hX
      obtain ⟨Y, hY, _⟩ := hstar X
      exact hn X Y hY (hX Y)
  have hc (X : K) (hX : X ∈ C) (hz : ∀ Y ∈ C, b Y X = 0) : X = 0 := by
    obtain ⟨Y, hY, hP⟩ := hstar X
    exact hn X Y hY (hz Y (hP hX))
  exact traceCoordinates_of_form Q P hspan hGtr b hs hnd ha hc

end ClassicalFPP.CompactMultiplicity
