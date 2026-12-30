import SharedGK.Modules.Basic
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Projection

/-! Trace identities for the sum of a parabolic subalgebra and the compact
Lie algebra, over the complex numbers. The restriction of the bilinear form
to the intersection is required to be nondegenerate. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace ClassicalFPP.CompactMultiplicity

private theorem trace_of_linear_splitting {G U V : Type*}
    [AddCommGroup G] [Module ℂ G] [FiniteDimensional ℂ G]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (i : U →ₗ[ℂ] G) (j : V →ₗ[ℂ] G) (r : G →ₗ[ℂ] U) (s : G →ₗ[ℂ] V)
    (h : i.comp r + j.comp s = LinearMap.id) (D : Module.End ℂ G) :
    LinearMap.trace ℂ G D =
      LinearMap.trace ℂ U (r.comp (D.comp i)) +
        LinearMap.trace ℂ V (s.comp (D.comp j)) := by
  calc
    _ = LinearMap.trace ℂ G (D.comp (i.comp r + j.comp s)) := by rw [h, LinearMap.comp_id]
    _ = LinearMap.trace ℂ G ((D.comp i).comp r) +
        LinearMap.trace ℂ G ((D.comp j).comp s) := by
      simp only [LinearMap.comp_add, map_add, LinearMap.comp_assoc]
    _ = _ := by rw [LinearMap.trace_comp_comm' r, LinearMap.trace_comp_comm' s]

set_option backward.isDefEq.respectTransparency false in
/-- For compatible parabolic and compact decompositions, the negative
adjoint trace on the compact complement equals the adjoint trace of the
parabolic component on the parabolic algebra. The compact component has
zero trace on the compact complement when its action has zero diagonal
block on the intersection and zero trace on the whole compact algebra. -/
theorem neg_trace_adjoint_parabolicComplement
    {G K C W : Type*}
    [LieRing G] [LieAlgebra ℂ G] [FiniteDimensional ℂ G]
    [LieRing K] [LieAlgebra ℂ K] [FiniteDimensional ℂ K]
    [AddCommGroup C] [Module ℂ C] [FiniteDimensional ℂ C]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (P : LieSubalgebra ℂ G) (u : K →ₗ⁅ℂ⁆ G)
    (iC : C →ₗ[ℂ] K) (iW : W →ₗ[ℂ] K)
    (rP : G →ₗ[ℂ] P) (rW : G →ₗ[ℂ] W)
    (rC : K →ₗ[ℂ] C) (sW : K →ₗ[ℂ] W)
    (hG : P.incl.toLinearMap.comp rP + (u.toLinearMap.comp iW).comp rW = LinearMap.id)
    (hK : iC.comp rC + iW.comp sW = LinearMap.id)
    (hP : rP.comp P.incl.toLinearMap = LinearMap.id)
    (hW : rW.comp u.toLinearMap = sW)
    (hGtrace : ∀ X, LinearMap.trace ℂ G (LieAlgebra.ad ℂ G X) = 0)
    (hKtrace : ∀ X, LinearMap.trace ℂ K (LieAlgebra.ad ℂ K X) = 0)
    (hC : ∀ Z, rC.comp ((LieAlgebra.ad ℂ K (iW Z)).comp iC) = 0)
    (Y : P) (Z : W) :
    -LinearMap.trace ℂ W
      (rW.comp ((LieAlgebra.ad ℂ G ((Y : G) + u (iW Z))).comp
        (u.toLinearMap.comp iW))) =
      LinearMap.trace ℂ P (LieAlgebra.ad ℂ P Y) := by
  let D := LieAlgebra.ad ℂ G (Y : G)
  let F := LieAlgebra.ad ℂ G (u (iW Z))
  let H := LieAlgebra.ad ℂ K (iW Z)
  let j := u.toLinearMap.comp iW
  have hPG : D.comp P.incl.toLinearMap = P.incl.toLinearMap.comp (LieAlgebra.ad ℂ P Y) := by
    ext z
    rfl
  have hPP : rP.comp (D.comp P.incl.toLinearMap) = LieAlgebra.ad ℂ P Y := by
    rw [hPG, ← LinearMap.comp_assoc, hP, LinearMap.id_comp]
  have hpt := trace_of_linear_splitting P.incl.toLinearMap j rP rW hG D
  have hzG : LinearMap.trace ℂ G D = 0 := hGtrace _
  rw [hzG, hPP] at hpt
  have hFu : rW.comp (F.comp j) = sW.comp (H.comp iW) := by
    ext w
    change rW ⁅u (iW Z), u (iW w)⁆ = sW ⁅iW Z, iW w⁆
    rw [← u.map_lie]
    exact DFunLike.congr_fun hW _
  have hkt := trace_of_linear_splitting iC iW rC sW hK H
  have hzK : LinearMap.trace ℂ K H = 0 := hKtrace _
  have hC' : rC.comp (H.comp iC) = 0 := hC Z
  rw [hzK, hC', map_zero, zero_add] at hkt
  have hFt : LinearMap.trace ℂ W (rW.comp (F.comp j)) = 0 := by
    rw [hFu]
    exact hkt.symm
  change -LinearMap.trace ℂ W
      (rW.comp ((LieAlgebra.ad ℂ G ((Y : G) + u (iW Z))).comp j)) = _
  have hsum : LieAlgebra.ad ℂ G ((Y : G) + u (iW Z)) = D + F := map_add _ _ _
  rw [hsum, LinearMap.add_comp, LinearMap.comp_add, map_add, hFt, add_zero]
  exact (eq_neg_of_add_eq_zero_left hpt.symm).symm

/-- The sum of the diagonal coefficients obtained by differentiating the
compact projection of the adjoint action is the negative trace of the
compressed adjoint endomorphism. -/
theorem sum_parabolicComplement_bracket_coeff_eq_neg_trace
    {G W J : Type*} [LieRing G] [LieAlgebra ℂ G]
    [AddCommGroup W] [Module ℂ W] [Fintype J]
    (e : Module.Basis J ℂ W) (i : W →ₗ[ℂ] G) (r : G →ₗ[ℂ] W) (X : G) :
    (∑ j, e.repr (r ⁅i (e j), X⁆) j) =
      -LinearMap.trace ℂ W (r.comp ((LieAlgebra.ad ℂ G X).comp i)) := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℂ e, Matrix.trace, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have he : ⁅i (e j), X⁆ = -⁅X, i (e j)⁆ := (lie_skew (x := i (e j)) (y := X)).symm
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply,
    LieAlgebra.ad_apply, he, map_neg, Finsupp.neg_apply]

/-- An endomorphism skew with respect to a nondegenerate bilinear form on a
finite-dimensional complex vector space has trace zero. -/
theorem trace_eq_zero_of_bilinForm_skew
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (B : LinearMap.BilinForm ℂ V) (hB : B.Nondegenerate)
    (A : Module.End ℂ V) (hA : ∀ x y, B (A x) y = -B x (A y)) :
    LinearMap.trace ℂ V A = 0 := by
  let d := B.toDual hB
  have hc : d.conj A = -(Module.Dual.transpose (R := ℂ) A) := by
    ext f y
    change B (A (d.symm f)) y = -(f (A y))
    rw [hA, LinearMap.BilinForm.apply_toDual_symm_apply]
  have ht := LinearMap.trace_conj' A d
  rw [hc, map_neg (LinearMap.trace ℂ (Module.Dual ℂ V)), LinearMap.trace_transpose'] at ht
  have h : (2 : ℂ) * LinearMap.trace ℂ V A = 0 := by
    rw [two_mul]
    calc
      _ = -LinearMap.trace ℂ V A + LinearMap.trace ℂ V A := congrArg (· + LinearMap.trace ℂ V A) ht.symm
      _ = 0 := neg_add_cancel _
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

set_option backward.isDefEq.respectTransparency false in
/-- An invariant symmetric form nondegenerate on the intersection on the compact Lie
algebra gives compatible projections for a parabolic tangent sum.
The adjoint action of a vector in the compact orthogonal complement
has zero diagonal block on the intersection. -/
theorem exists_parabolicCompactSplittings_of_invariant_form
    {G K : Type*} [LieRing G] [LieAlgebra ℂ G] [LieRing K] [LieAlgebra ℂ K]
    [FiniteDimensional ℂ K]
    (P : LieSubalgebra ℂ G) (u : K →ₗ⁅ℂ⁆ G) (hu : Function.Injective u)
    (hspan : P.toSubmodule ⊔ u.toLinearMap.range = ⊤)
    (B : LinearMap.BilinForm ℂ K) (hSymm : B.IsSymm)
    (hNondeg : ∀ X ∈ (P.comap u).toSubmodule,
      (∀ Y ∈ (P.comap u).toSubmodule, B Y X = 0) → X = 0)
    (hInv : ∀ X Y Z : K, B ⁅X, Y⁆ Z = -B Y ⁅X, Z⁆) :
    let C := (P.comap u).toSubmodule
    let W := B.orthogonal C
    ∃ (rP : G →ₗ[ℂ] P) (rW : G →ₗ[ℂ] W)
      (rC : K →ₗ[ℂ] C) (sW : K →ₗ[ℂ] W),
      P.incl.toLinearMap.comp rP + (u.toLinearMap.comp W.subtype).comp rW = LinearMap.id ∧
      C.subtype.comp rC + W.subtype.comp sW = LinearMap.id ∧
      rP.comp P.incl.toLinearMap = LinearMap.id ∧
      rW.comp u.toLinearMap = sW ∧
      ∀ Z : W, rC.comp ((LieAlgebra.ad ℂ K (Z : K)).comp C.subtype) = 0 := by
  intro C W
  have hK : IsCompl C W := (B.isCompl_orthogonal_iff_disjoint hSymm.isRefl).mpr
    (Submodule.disjoint_def.mpr fun x hxC hxW ↦
      hNondeg x hxC (B.mem_orthogonal_iff.mp hxW))
  let i : W →ₗ[ℂ] G := u.toLinearMap.comp W.subtype
  have hi : Function.Injective i := hu.comp Subtype.val_injective
  have hGC : IsCompl P.toSubmodule i.range := by
    refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr ?_⟩
    · rintro x hx ⟨z, rfl⟩
      have hz : (z : K) ∈ C := hx
      have hzero := Submodule.disjoint_def.mp hK.disjoint (z : K) hz z.property
      change u (z : K) = 0
      rw [hzero, map_zero]
    · rw [← top_le_iff, ← hspan]
      refine sup_le le_sup_left ?_
      rintro _ ⟨z, rfl⟩
      let c := C.projectionOnto W hK z
      let w := W.projectionOnto C hK.symm z
      have hz : (c : K) + (w : K) = z := Submodule.projection_add_projection_eq_self hK z
      rw [← hz, map_add]
      exact Submodule.add_mem_sup (show u (c : K) ∈ P.toSubmodule from c.property)
        (show u (w : K) ∈ i.range from ⟨w, rfl⟩)
  let rP : G →ₗ[ℂ] P := P.toSubmodule.projectionOnto i.range hGC
  let rW : G →ₗ[ℂ] W := LinearMap.linearProjOfIsCompl P.toSubmodule i hi hGC.symm
  let rC := C.projectionOnto W hK
  let sW := W.projectionOnto C hK.symm
  refine ⟨rP, rW, rC, sW, ?_, ?_, ?_, ?_, ?_⟩
  · ext x
    have hw : i (rW x) = (i.range.projectionOnto P.toSubmodule hGC.symm x : G) := by
      change i ((LinearEquiv.ofInjective i hi).symm _) = _
      exact congrArg Subtype.val ((LinearEquiv.ofInjective i hi).apply_symm_apply _)
    change (rP x : G) + i (rW x) = x
    rw [hw]
    exact Submodule.projection_add_projection_eq_self hGC x
  · exact LinearMap.ext (Submodule.projection_add_projection_eq_self hK)
  · apply LinearMap.ext
    intro x
    exact Submodule.projectionOnto_apply_left hGC x
  · apply LinearMap.ext
    intro z
    change rW (u z) = sW z
    have hz : (rC z : K) + (sW z : K) = z :=
      Submodule.projection_add_projection_eq_self hK z
    have hp : u (rC z : K) ∈ P.toSubmodule := (rC z).property
    have hzero : rW (u (rC z : K)) = 0 :=
      LinearMap.linearProjOfIsCompl_apply_right' P.toSubmodule i hi hGC.symm _ hp
    have hleft : rW (i (sW z)) = sW z :=
      LinearMap.linearProjOfIsCompl_apply_left P.toSubmodule i hi hGC.symm (sW z)
    conv_lhs => rw [← hz, map_add, map_add]
    exact (congrArg₂ (· + ·) hzero hleft).trans (zero_add _)
  · intro Z
    apply LinearMap.ext
    intro c
    have hW : ⁅(Z : K), (c : K)⁆ ∈ W := by
      apply B.mem_orthogonal_iff.mpr
      intro n hn
      have hcn : ⁅(c : K), n⁆ ∈ C := (P.comap u).lie_mem c.property hn
      have h := hInv (c : K) n (Z : K)
      rw [(B.mem_orthogonal_iff.mp Z.property) _ hcn] at h
      rw [← lie_skew (x := (Z : K)) (y := (c : K)), map_neg,
        neg_eq_zero.mp h.symm, neg_zero]
    exact Submodule.projectionOnto_apply_of_mem_right hK hW

end ClassicalFPP.CompactMultiplicity
