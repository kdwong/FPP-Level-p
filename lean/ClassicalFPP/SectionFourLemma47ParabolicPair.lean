import SharedGK.Modules.Subpairs
import ClassicalFPP.SectionFourLemma47LeviPair
import ClassicalFPP.SplitAdjointParabolic
import TauCeti.Algebra.Coalgebra.Subcomodule.Lattice

/-! The rational parabolic pair for the enlarged split datum. -/

noncomputable section
open LieAlgebra Matrix Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct BigOperators

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} (d : Fin n → ℝ)

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "B" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate d
local notation "Q" => lemma47SplitAmbientPair d
local notation "L" => lemma47OriginalSplitLeviLie n d
local notation "p" => lemma47OriginalSplitParabolicLie n d
local notation "H" => ((1 : ℂ) ⊗ₜ[ℝ] lemma47OriginalSplitElement d)
local notation "e" => symplecticComplexification (I := Fin n)
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ) d

local instance : TauCeti.Comodule ℂ B g := (Q).adjoint

local instance : Module.Flat ℂ B :=
  @Module.Flat.of_free ℂ B _ _ _ (Module.Free.of_divisionRing ℂ B)

private theorem split_lie_apply (v : g) (i j : Fin n ⊕ Fin n) :
    ((e) ⁅H, v⁆).val i j = algebraMap ℝ ℂ (w i - w j) * ((e) v).val i j := by
  rw [LieEquiv.map_lie]
  change (((e) H).val * ((e) v).val - ((e) v).val * ((e) H).val) i j = _
  rw [lemma47ComplexSplitElement_matrix d, Matrix.sub_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal, map_sub, sub_mul]
  rw [mul_comm (((e) v).val i j)]

private theorem original_splitComponent_eigen (r : ℝ) (v : g) :
    let u := (e).symm (lemma47MatrixSplitComponent d r ((e) v))
    ⁅H, u⁆ = (r : ℂ) • u := by
  intro u
  apply (e).injective
  apply Subtype.ext
  ext i j
  change ((e) ⁅H, u⁆).val i j = ((e) ((r : ℂ) • u)).val i j
  rw [split_lie_apply]
  rw [map_smul]
  change algebraMap ℝ ℂ (w i - w j) * ((e) u).val i j = (r : ℂ) * ((e) u).val i j
  dsimp only [u]
  rw [(e).apply_symm_apply, lemma47MatrixSplitComponent_apply]
  by_cases h : w i - w j = r
  · rw [h, if_pos rfl]
    rfl
  · rw [if_neg h, mul_zero, mul_zero]

private theorem split_eigen_entry_zero (r : ℝ) (v : g)
    (hv : ⁅H, v⁆ = (r : ℂ) • v) (i j : Fin n ⊕ Fin n) (h : w i - w j ≠ r) :
    ((e) v).val i j = 0 := by
  have he := congrArg (fun u : g ↦ ((e) u).val i j) hv
  rw [split_lie_apply, map_smul] at he
  change algebraMap ℝ ℂ (w i - w j) * ((e) v).val i j =
    algebraMap ℝ ℂ r * ((e) v).val i j at he
  have hz : (algebraMap ℝ ℂ (w i - w j) - algebraMap ℝ ℂ r) * ((e) v).val i j = 0 := by
    rw [sub_mul, he, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left
    (sub_ne_zero.mpr (fun heq ↦ h (Complex.ofReal_injective heq)))

private def lemma47SplitRationalEigenspace (r : ℝ) :
    letI := (Q).adjoint
    TauCeti.Subcomodule ℂ B g :=
  lemma47SplitAdjointEigenspace d (r : ℂ)

private theorem mem_lemma47SplitRationalEigenspace (r : ℝ) (v : g) :
    letI := (Q).adjoint
    v ∈ lemma47SplitRationalEigenspace d r ↔ ⁅H, v⁆ = (r : ℂ) • v :=
  lemma47SplitAdjointEigenspace_mem d (r : ℂ) v

/-- The nonnegative adjoint grading of a real split diagonal gives the
Lie algebra of its descending flag. This includes repeated split values. -/
theorem lemma47_nonnegativeAdjoint_eq_splitParabolic :
    nonnegativeAdjointSubalgebra H = p := by
  apply LieSubalgebra.toSubmodule_injective
  change (⨆ r : {r : ℝ // 0 ≤ r}, (LieAlgebra.ad ℂ g H).eigenspace (r.val : ℂ)) =
    (p).toSubmodule
  apply le_antisymm
  · apply iSup_le
    intro r v hv
    change ((e) v).val.BlockTriangular (fun i ↦ -w i)
    intro i j hij
    exact split_eigen_entry_zero d r.val v (Module.End.mem_eigenspace_iff.mp hv) i j (by
      have h := neg_lt_neg_iff.mp hij
      have hr := r.property
      linarith)
  · intro v hv
    let Y (r : ℝ) : g := (e).symm (lemma47MatrixSplitComponent d r ((e) v))
    have hY : (∑ r ∈ lemma47MatrixSplitDegrees d, Y r) = v := by
      change (∑ r ∈ lemma47MatrixSplitDegrees d,
        (e).symm (lemma47MatrixSplitComponent d r ((e) v))) = v
      rw [← map_sum (e).symm, lemma47MatrixSplitComponent_sum, (e).symm_apply_apply]
    rw [← hY]
    apply Submodule.sum_mem
    intro r _
    by_cases hr : 0 ≤ r
    · exact Submodule.mem_iSup_of_mem ⟨r, hr⟩
        (Module.End.mem_eigenspace_iff.mpr (original_splitComponent_eigen d r v))
    · have hzero : Y r = 0 := by
        apply (e).injective
        apply Subtype.ext
        ext i j
        change ((e) ((e).symm (lemma47MatrixSplitComponent d r ((e) v)))).val i j =
          ((e) (0 : g)).val i j
        rw [(e).apply_symm_apply, map_zero, lemma47MatrixSplitComponent_apply]
        split
        · have h := ‹w i - w j = r›
          have hp : ((e) v).val.BlockTriangular (fun i ↦ -w i) := hv
          exact hp (i := i) (j := j) (by linarith)
        · rfl
      rw [hzero]
      exact Submodule.zero_mem _

/-- The flag parabolic is a rational subcomodule for the split compact group. -/
def lemma47SplitParabolicSubcomodule :
    letI := (Q).adjoint
    TauCeti.Subcomodule ℂ B g := by
  let _ := (Q).adjoint
  let U := ⨆ r : {r : ℝ // 0 ≤ r}, lemma47SplitRationalEigenspace d r.val
  have hU : U.toSubmodule = (p).toSubmodule := by
    change (⨆ r : {r : ℝ // 0 ≤ r}, lemma47SplitRationalEigenspace d r.val).toSubmodule = _
    rw [TauCeti.Subcomodule.iSup_toSubmodule, ← lemma47_nonnegativeAdjoint_eq_splitParabolic d]
    change _ = ⨆ r : {r : ℝ // 0 ≤ r}, (LieAlgebra.ad ℂ g H).eigenspace (r.val : ℂ)
    apply congrArg (fun V : {r : ℝ // 0 ≤ r} → Submodule ℂ g ↦ ⨆ r, V r)
    funext r
    apply Submodule.ext
    intro v
    exact (mem_lemma47SplitRationalEigenspace d r.val v).trans
      Module.End.mem_eigenspace_iff.symm
  refine TauCeti.Subcomodule.ofSubmodule (p).toSubmodule ?_
  rw [← hU]
  exact fun _ hx ↦ U.coact_mem hx

/-- The split flag parabolic with the rational compact group used in
ordinary induction. -/
def lemma47SplitParabolicPair : GKCoordinates B p where
  inclusion := (LieSubalgebra.inclusion (lemma47OriginalSplitLevi_le_parabolic n d)).comp
    (lemma47SplitLeviPair d).inclusion
  adjoint :=
    letI := (Q).adjoint
    (lemma47SplitParabolicSubcomodule d).instComodule

theorem lemma47SplitParabolicPair_inclusion :
    (p).incl.comp (lemma47SplitParabolicPair d).inclusion = (Q).inclusion := rfl

theorem lemma47SplitParabolicPair_adjoint :
    ((p).incl.toLinearMap.rTensor B).comp (lemma47SplitParabolicPair d).adjoint.coact =
      (Q).adjoint.coact.comp (p).incl.toLinearMap :=
  letI := (Q).adjoint
  (lemma47SplitParabolicSubcomodule d).subtype.map_coact

private def splitZeroFactor (r : ℝ) :
    letI := (Q).adjoint
    TauCeti.Comodule.Hom ℂ B g g := by
  letI := (Q).adjoint
  let F : TauCeti.Comodule.Hom ℂ B g g :=
    RationalComodule.fixedAdjointShiftHom (Q).adjoint (lemma47SplitAdjoint_bracket d)
      H (lemma47SplitAmbientPair_adjoint_fixes_split d) (r : ℂ)
  refine ⟨(-(r : ℂ))⁻¹ • F.toLinearMap, ?_⟩
  apply LinearMap.ext
  intro v
  change ((-(r : ℂ))⁻¹ • F.toLinearMap).rTensor B ((Q).adjoint.coact v) =
    (Q).adjoint.coact (((-(r : ℂ))⁻¹ • F.toLinearMap) v)
  have hF : F.toLinearMap.rTensor B ((Q).adjoint.coact v) =
      (Q).adjoint.coact (F.toLinearMap v) := F.map_coact_apply v
  rw [LinearMap.rTensor_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, hF]

/-- A finite product of shifted adjoint operators gives the rational
projection to split degree zero. -/
private def splitZeroProjection : letI := (Q).adjoint; TauCeti.Comodule.Hom ℂ B g g := by
  letI := (Q).adjoint
  classical
  exact ((lemma47MatrixSplitDegrees d).erase 0).toList.foldr
    (fun r F ↦ (splitZeroFactor d r).comp F) (TauCeti.Comodule.Hom.id ℂ B g)

private theorem splitZeroProjection_on_component (v : g) (r : ℝ)
    (hr : r ∈ lemma47MatrixSplitDegrees d) :
    (splitZeroProjection d).toLinearMap ((e).symm (lemma47MatrixSplitComponent d r ((e) v))) =
      if r = 0 then (e).symm (lemma47MatrixSplitComponent d r ((e) v)) else 0 := by
  classical
  let G := splitZeroFactor d
  let u := (e).symm (lemma47MatrixSplitComponent d r ((e) v))
  have hu : ⁅H, u⁆ = (r : ℂ) • u := original_splitComponent_eigen d r v
  let c (s : ℝ) : ℂ := (-(s : ℂ))⁻¹ * ((r : ℂ) - (s : ℂ))
  have hG (s : ℝ) : (G s).toLinearMap u = c s • u := by
    change (-(s : ℂ))⁻¹ • (⁅H, u⁆ - (s : ℂ) • u) = _
    rw [hu, ← sub_smul, ← mul_smul]
  let f (s : ℝ) (T : TauCeti.Comodule.Hom ℂ B g g) := (G s).comp T
  have hprod (l : List ℝ) :
      (l.foldr f (TauCeti.Comodule.Hom.id ℂ B g)).toLinearMap u =
        (l.map c).prod • u := by
    induction l with
    | nil =>
        change u = (1 : ℂ) • u
        rw [one_smul]
    | cons a l ih =>
        change (G a).toLinearMap ((l.foldr f (TauCeti.Comodule.Hom.id ℂ B g)).toLinearMap u) = _
        rw [ih, map_smul, hG, List.map_cons, List.prod_cons]
        exact (smul_comm (List.map c l).prod (c a) u).trans (mul_smul _ _ _).symm
  let l := ((lemma47MatrixSplitDegrees d).erase 0).toList
  change (l.foldr f (TauCeti.Comodule.Hom.id ℂ B g)).toLinearMap u = _
  rw [hprod]
  by_cases h : r = 0
  · rw [if_pos h]
    suffices (l.map c).prod = 1 by
      rw [this, one_smul]
    apply List.prod_eq_one
    intro z hz
    obtain ⟨s, hs, he⟩ := List.mem_map.mp hz
    have hs' : s ≠ 0 := (Finset.mem_erase.mp (Finset.mem_toList.mp hs)).1
    have hC : (s : ℂ) ≠ 0 := by exact_mod_cast hs'
    rw [← he]
    change (-(s : ℂ))⁻¹ * ((r : ℂ) - (s : ℂ)) = 1
    rw [h, Complex.ofReal_zero, zero_sub, inv_mul_cancel₀ (neg_ne_zero.mpr hC)]
  · rw [if_neg h]
    have hm : r ∈ l := Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨h, hr⟩)
    have hz : (0 : ℂ) ∈ l.map c :=
      List.mem_map.mpr ⟨r, hm, by
        change (-(r : ℂ))⁻¹ * ((r : ℂ) - (r : ℂ)) = 0
        rw [sub_self, mul_zero]⟩
    rw [List.prod_eq_zero hz, zero_smul]

private theorem splitZeroProjection_entry (v : g) (i j : Fin n ⊕ Fin n) :
    ((e) ((splitZeroProjection d).toLinearMap v)).val i j =
      if w i = w j then ((e) v).val i j else 0 := by
  classical
  let u (r : ℝ) := (e).symm (lemma47MatrixSplitComponent d r ((e) v))
  have hu : (∑ r ∈ lemma47MatrixSplitDegrees d, u r) = v := by
    change (∑ r ∈ lemma47MatrixSplitDegrees d,
      (e).symm (lemma47MatrixSplitComponent d r ((e) v))) = v
    rw [← map_sum (e).symm, lemma47MatrixSplitComponent_sum, (e).symm_apply_apply]
  have hf : (splitZeroProjection d).toLinearMap v = u 0 := by
    calc
      (splitZeroProjection d).toLinearMap v =
          (splitZeroProjection d).toLinearMap (∑ r ∈ lemma47MatrixSplitDegrees d, u r) :=
        congrArg ((splitZeroProjection d).toLinearMap) hu.symm
      _ = ∑ r ∈ lemma47MatrixSplitDegrees d, (splitZeroProjection d).toLinearMap (u r) := map_sum _ _ _
      _ = ∑ r ∈ lemma47MatrixSplitDegrees d, if r = 0 then u 0 else 0 := by
        apply Finset.sum_congr rfl
        intro r hr
        rw [splitZeroProjection_on_component d v r hr]
        split
        · subst r
          rfl
        · rfl
      _ = u 0 := by
        have h0 := lemma47MatrixSplitDegrees_mem d i i
        rw [sub_self] at h0
        simp [h0]
  rw [hf]
  change ((e) ((e).symm (lemma47MatrixSplitComponent d 0 ((e) v)))).val i j = _
  rw [(e).apply_symm_apply, lemma47MatrixSplitComponent_apply]
  simp only [sub_eq_zero]

/-- Every element of the split nilradical is a bracket in the actual
parabolic. In each nonzero split degree the grading element acts by a
nonzero scalar. -/
theorem lemma47SplitLeviProjection_kernel_exists_bracket (X : p)
    (hX : lemma47OriginalSplitLeviProjection n d X = 0) :
    ∃ Y Z : p, ⁅Y, Z⁆ = X := by
  classical
  let U (a : ℝ) := (e).symm (lemma47MatrixSplitComponent d a ((e) X.val))
  have hp (a : ℝ) : U a ∈ p := by
    change ((e) (U a)).val.BlockTriangular (fun i ↦ -w i)
    intro i j hij
    change ((e) ((e).symm (lemma47MatrixSplitComponent d a ((e) X.val)))).val i j = 0
    rw [(e).apply_symm_apply, lemma47MatrixSplitComponent_apply]
    split
    · exact X.property hij
    · rfl
  have hH : H ∈ p := by
    change ((e) H).val.BlockTriangular (fun i ↦ -w i)
    rw [lemma47ComplexSplitElement_matrix d]
    intro i j hij
    exact Matrix.diagonal_apply_ne _ (fun h ↦ (ne_of_gt hij) (congrArg (fun k ↦ -w k) h))
  let D := lemma47MatrixSplitDegrees d
  let U' (a : ℝ) : p := ⟨U a, hp a⟩
  let Y : p := ⟨H, hH⟩
  have hU0 : U 0 = 0 := by
    let x : lemma47SplitParabolicMatrixLie (S := ℂ) d := ⟨(e) X.val, X.property⟩
    have he : U 0 = (lemma47OriginalSplitLeviProjection n d X).val := by
      apply (e).injective
      apply Subtype.ext
      change ((e) ((e).symm (lemma47MatrixSplitComponent d 0 ((e) X.val)))).val =
        ((e) ((e).symm (lemma47SplitLeviProjection d x).val)).val
      rw [(e).apply_symm_apply, (e).apply_symm_apply]
      ext i j
      simp only [lemma47MatrixSplitComponent_apply, sub_eq_zero]
      rfl
    rw [he, hX]
    rfl
  refine ⟨Y, ∑ a ∈ D.erase 0, (a : ℂ)⁻¹ • U' a, ?_⟩
  have he (a : ℝ) (ha : a ∈ D.erase 0) : ⁅Y, (a : ℂ)⁻¹ • U' a⁆ = U' a := by
    have hne : (a : ℂ) ≠ 0 := by exact_mod_cast (Finset.mem_erase.mp ha).1
    apply Subtype.ext
    change ⁅H, (a : ℂ)⁻¹ • U a⁆ = U a
    have hsmul : ⁅H, (a : ℂ)⁻¹ • U a⁆ = (a : ℂ)⁻¹ • ⁅H, U a⁆ :=
      (LieAlgebra.ad ℂ g H).map_smul _ _
    have heigen : ⁅H, U a⁆ = (a : ℂ) • U a := original_splitComponent_eigen d a X.val
    rw [hsmul, heigen, ← mul_smul, inv_mul_cancel₀ hne, one_smul]
  rw [lie_sum]
  have hsum' : (∑ a ∈ D.erase 0, ⁅Y, (a : ℂ)⁻¹ • U' a⁆) = ∑ a ∈ D.erase 0, U' a :=
    Finset.sum_congr rfl he
  rw [hsum']
  apply Subtype.ext
  change (p).incl (∑ a ∈ D.erase 0, U' a) = X.val
  rw [map_sum]
  change (∑ a ∈ D.erase 0, U a) = X.val
  have hsum : (∑ a ∈ D, U a) = X.val := by
    change (∑ a ∈ D, (e).symm (lemma47MatrixSplitComponent d a ((e) X.val))) = _
    rw [← map_sum (e).symm, lemma47MatrixSplitComponent_sum, (e).symm_apply_apply]
  by_cases h0 : 0 ∈ D
  · simpa only [hU0, add_zero, hsum] using Finset.sum_erase_add D U h0
  · rwa [Finset.erase_eq_of_notMem h0]

/-- The parabolic projection onto the split Levi respects the full
rational compact action. -/
theorem lemma47SplitParabolicProjection_adjoint :
    ((lemma47OriginalSplitLeviProjection n d).toLinearMap.rTensor B).comp
      (lemma47SplitParabolicPair d).adjoint.coact =
    (lemma47SplitLeviPair d).adjoint.coact.comp
      (lemma47OriginalSplitLeviProjection n d).toLinearMap := by
  let F := (splitZeroProjection d).toLinearMap
  let i := (L).incl.toLinearMap
  let j := (p).incl.toLinearMap
  let P := (lemma47OriginalSplitLeviProjection n d).toLinearMap
  have hF : F.comp j = i.comp P := by
    apply LinearMap.ext
    intro v
    apply (e).injective
    apply Subtype.ext
    ext a b
    change ((e) (F v.val)).val a b = ((e) (P v).val).val a b
    rw [splitZeroProjection_entry]
    change _ = ((e) ((e).symm
      (lemma47SplitLeviProjection (S := ℂ) d ⟨(e) v.val, v.property⟩).val)).val a b
    rw [(e).apply_symm_apply]
    rfl
  apply LinearMap.ext
  intro v
  have hi : Function.Injective (i.rTensor B) :=
    Module.Flat.rTensor_preserves_injective_linearMap i Subtype.val_injective
  apply hi
  change i.rTensor B (P.rTensor B ((lemma47SplitParabolicPair d).adjoint.coact v)) =
    i.rTensor B ((lemma47SplitLeviPair d).adjoint.coact (P v))
  rw [← LinearMap.rTensor_comp_apply, ← hF, LinearMap.rTensor_comp_apply]
  rw [show j.rTensor B ((lemma47SplitParabolicPair d).adjoint.coact v) =
      (Q).adjoint.coact (j v) from
    LinearMap.congr_fun (lemma47SplitParabolicPair_adjoint d) v]
  rw [show i.rTensor B ((lemma47SplitLeviPair d).adjoint.coact (P v)) =
      (Q).adjoint.coact (i (P v)) from
    LinearMap.congr_fun (lemma47SplitLeviPair_adjoint d) (P v)]
  rw [show i (P v) = F (j v) from (LinearMap.congr_fun hF v).symm]
  exact (splitZeroProjection d).map_coact_apply (j v)

instance (priority := 100) lemma47SplitParabolicPresentation :
    (lemma47SplitParabolicPair d).Presentation :=
  (lemma47SplitAmbientPresentation d).subalgebra
    (lemma47SplitParabolicPair d) (lemma47SplitParabolicPair_inclusion d)
    (lemma47SplitParabolicPair_adjoint d)

end ClassicalFPP.SectionFour
