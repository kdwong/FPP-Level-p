import ClassicalFPP.ComplexRootSpaceDeterminant
import ClassicalFPP.LeviChamberHalfSum
import ClassicalFPP.CompactHighestGrading
import ClassicalFPP.CompactRadicalGradingTrace
import ClassicalFPP.CompactLieReductive
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AmbientRootNormalization

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 850000

open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.RootData TauCeti.Comodule
open scoped TensorProduct Classical

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B} {D : CompactWeightData P}
  (C : BottomLayerCartan D Q)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "R" => fun α : D.h.root ↦ (rootSpace D.h (α.1 : D.h → ℂ)).toSubmodule
local notation "S" => Finset.univ.filter (fun α : D.h.root ↦ 0 < (α.1 C.compactGrading).re)
local notation "U" => P.k.comap Q.u.incl

omit [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] in
theorem finrank_compactRootSpace (α : D.h.root) : Module.finrank ℂ ((R) α) = 1 := by
  let : HasCentralRadical ℂ P.k := P.compact_hasCentralRadical
  let J := derivedSeries ℂ P.k 1
  let b := D.h.comap J.incl
  let : b.IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries D.h
  let : IsKilling ℂ J := isKilling_derivedSeries
  obtain ⟨β, hβ⟩ := exists_root_comap_derivedSeries D.h α
  have hD := center_sup_derived_toSubmodule (K := ℂ) (L := P.k)
  have hle := rootSpace_le_derivedSeries D.h (α.1 : D.h → ℂ) (D.h.isNonZero_coe_root α)
  let f : ((R) α) →ₗ[ℂ] rootSpace b (β.1 : b → ℂ) :=
    { toFun := fun x ↦ ⟨⟨x, hle x.property⟩, by
        simpa only [show (β.1 : b → ℂ) = fun H ↦ α.1 ⟨H.1.1, H.2⟩ from funext hβ] using
          mem_rootSpace_comap_ideal_of_mem D.h J hD (α.1 : D.h → ℂ) ⟨x, hle x.property⟩ x.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hf : Function.Injective f := fun x y h ↦
    Subtype.ext (congrArg (fun z : rootSpace b (β.1 : b → ℂ) ↦ (z.1 : P.k)) h)
  have hupper := f.finrank_le_finrank_of_injective hf
  rw [IsKilling.finrank_rootSpace_eq_one β.1 (b.isNonZero_coe_root β)] at hupper
  have hlower : 1 ≤ Module.finrank ℂ ((R) α) := by
    apply Nat.one_le_iff_ne_zero.mpr
    intro hz
    exact α.1.genWeightSpace_ne_bot' (LieSubmodule.toSubmodule_injective (Submodule.finrank_eq_zero.mp hz))
  exact le_antisymm hupper hlower

private theorem compactGrading_coe :
    (Q.grading : 𝔤) = ((C.compactGrading : P.k) : 𝔤) :=
  (congrArg Subtype.val C.grading_eq).symm.trans (C.include_eq C.compactGrading)

/-- The fine grading takes real values on the compact roots. -/
theorem compactRoot_grading_real (α : D.h.root) : (α.1 C.compactGrading).im = 0 := by
  obtain ⟨Y, hY⟩ := Q.imaginary_compact
  obtain ⟨x, hx, hx0⟩ := α.1.exists_ne_zero
  have hg : (Q.grading : 𝔤) ∈ P.k := C.compactGrading_coe.symm ▸ (C.compactGrading : P.k).property
  exact compactImaginary_adjoint_eigenvalue_real _ Y hg hY _ (fun h ↦ hx0 (Subtype.ext h)) _
    (by rw [C.compactGrading_coe]
        exact congrArg P.k.incl (C.compactRootSpace_lie_eq_smul α.1.toLinear hx C.compactGrading))

private def compactRadicalAsLieSubmodule : LieSubmodule ℂ D.h P.k where
  toSubmodule := Q.compactRadicalSubspace
  lie_mem := fun {T x} hx ↦ by
    let H := LieSubalgebra.inclusion (Q.cartan_le_levi.trans Q.levi_le_parabolic) (C.includeCompact T)
    have hx' : (x : 𝔤) ∈ Q.u := hx
    have h := (Q.radicalAction H ⟨x, hx'⟩).property
    change ⁅((T : P.k) : 𝔤), (x : 𝔤)⁆ ∈ Q.u
    rw [← C.include_eq T]
    exact (Q.radical_lie H ⟨x, hx'⟩) ▸ h

private theorem compactRadical_eq_iSup_roots :
    Q.compactRadicalSubspace = ⨆ α ∈ (S), (R) α := by
  have eig (a : Module.Dual ℂ D.h) {x : P.k} (hx : x ∈ rootSpace D.h (a : D.h → ℂ)) :
      (x : 𝔤) ∈ Q.gradingAction.eigenspace (a C.compactGrading) := by
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅(Q.grading : 𝔤), (x : 𝔤)⁆ = a C.compactGrading • (x : 𝔤)
    rw [C.compactGrading_coe]
    exact congrArg P.k.incl (C.compactRootSpace_lie_eq_smul a hx C.compactGrading)
  apply le_antisymm
  · change (C.compactRadicalAsLieSubmodule).toSubmodule ≤ _
    rw [congrArg LieSubmodule.toSubmodule (eq_iSup_inf_genWeightSpace (N := C.compactRadicalAsLieSubmodule)),
      LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun a x hx ↦ ?_
    by_cases hx0 : x = 0
    · rw [hx0]; exact Submodule.zero_mem _
    have hp : 0 < (a C.compactGrading).re := by
      by_contra hn
      have hd : Disjoint (Q.gradingAction.eigenspace (a C.compactGrading)) (Q.gradingPart {z | 0 < z.re}) :=
        Q.gradingAction.eigenspaces_iSupIndep.disjoint_biSup hn
      have hu : (x : 𝔤) ∈ Q.u.toSubmodule := hx.1
      rw [Q.radical_eq_gradingPart] at hu
      exact hx0 (Subtype.ext (Submodule.disjoint_def.mp hd _ (eig a.toLinear hx.2) hu))
    have hne : a.IsNonZero := by
      intro h
      have hz := congrFun h C.compactGrading
      change a C.compactGrading = 0 at hz
      rw [hz, Complex.zero_re] at hp
      exact (lt_irrefl _ hp)
    let α : D.h.root := ⟨a, by simpa only [LieSubalgebra.root, Finset.mem_filter, Finset.mem_univ, true_and] using hne⟩
    exact Submodule.mem_iSup_of_mem α (Submodule.mem_iSup_of_mem
      (show α ∈ (S) from Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩) hx.2)
  · refine iSup₂_le fun α hα x hx ↦ ?_
    change (x : 𝔤) ∈ Q.u.toSubmodule
    rw [Q.radical_eq_gradingPart]
    exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem
      (Finset.mem_filter.mp hα).2 (eig α.1.toLinear hx))

private def compactRadicalToCompact : U ≃ₗ[ℂ] Q.compactRadicalSubspace where
  toFun x := ⟨Q.compactRadicalCompactIncl x, x.val.property⟩
  invFun x := ⟨⟨(x.val : 𝔤), x.property⟩, x.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The compact part of the nilradical has a weight basis indexed by the
compact roots of strictly positive parabolic degree. -/
theorem exists_compactRadicalRootBasis :
    ∃ b : Module.Basis (↥(S)) ℂ U, ∀ (α : ↥(S)) (H : D.h),
      ⁅(C.includeCompact H : 𝔤), (((b α : U) : Q.u) : 𝔤)⁆ =
        α.val.1 H • (((b α : U) : Q.u) : 𝔤) := by
  have hV : Q.compactRadicalSubspace = ⨆ α : ↥(S), (R) α.val := by
    exact C.compactRadical_eq_iSup_roots.trans
      (iSup_subtype' (p := fun α : D.h.root ↦ α ∈ (S)) (f := fun α _ ↦ (R) α))
  obtain ⟨b, hb⟩ := exists_basis_of_rootLines D.h (fun α : ↥(S) ↦ α.val)
    Subtype.val_injective Q.compactRadicalSubspace hV
    (fun α ↦ finrank_compactRootSpace α.val)
  let e := compactRadicalToCompact (Q := Q)
  refine ⟨b.map e.symm, fun α H ↦ ?_⟩
  have h := C.compactRootSpace_lie_eq_smul α.val.1.toLinear (hb α) H
  rw [C.include_eq, Module.Basis.map_apply]
  exact congrArg P.k.incl h

theorem compactRadical_trace_cartan (T : D.h) :
    Q.compactRadicalTrace C.ambientPoints C.leviPoints (C.tangent T) =
      ∑ α ∈ (S), α.1 T := by
  let _ := Q.compactRadicalComodule C.ambientPoints C.leviPoints
  let _ := Q.radicalCoaction
  let A := RationalComodule.lieAction (B := B) (U) (C.tangent T)
  let F := LieAlgebra.ad ℂ P.k (T : P.k)
  let j : Hom ℂ B (U) Q.u := ⟨(U).incl.toLinearMap,
    Q.compactRadicalComodule_radical_inclusion C.ambientPoints C.leviPoints⟩
  have hA (x : U) : Q.compactRadicalCompactIncl (A x) = F (Q.compactRadicalCompactIncl x) := by
    apply Subtype.ext
    have h := RationalComodule.differential_natural (C.tangent T) j x
    rw [Q.coactComponent_tangent_radical] at h
    have hT : (Q.parabolicPair.inclusion (C.tangent T) : 𝔤) = ((T : P.k) : 𝔤) :=
      (DFunLike.congr_fun (Q.parabolic_inclusion.trans Q.levi_inclusion.symm) _).trans (C.tangent_eq T)
    have he := congrArg (fun y : Q.u ↦ (y : 𝔤)) h
    change (Q.radicalAction (Q.parabolicPair.inclusion (C.tangent T)) (x : Q.u) : 𝔤) =
      ((Q.compactRadicalCompactIncl (A x) : P.k) : 𝔤) at he
    rw [Q.radical_lie, hT] at he
    exact he.symm
  let e := compactRadicalToCompact (Q := Q)
  have hU : Set.MapsTo F Q.compactRadicalSubspace Q.compactRadicalSubspace :=
    fun x hx ↦ (C.compactRadicalAsLieSubmodule).lie_mem hx
  have hF (α : D.h.root) : Set.MapsTo F ((R) α) ((R) α) := fun x hx ↦
    (rootSpace D.h (α.1 : D.h → ℂ)).lie_mem hx
  have hcomp : e.conj A = F.restrict hU := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change Q.compactRadicalCompactIncl (A (e.symm x)) = F (x : P.k)
    have hx : Q.compactRadicalCompactIncl (e.symm x) = (x : P.k) :=
      congrArg Subtype.val (e.apply_symm_apply x)
    exact (hA (e.symm x)).trans (congrArg F hx)
  have hind : iSupIndep (fun α : (S) ↦ (R) α.val) :=
    (LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace' ℂ D.h P.k)).comp
      (Subtype.val_injective.comp Subtype.val_injective)
  have htrace (α : D.h.root) : LinearMap.trace ℂ ((R) α) (F.restrict (hF α)) = α.1 T := by
    have he : F.restrict (hF α) = α.1 T • LinearMap.id := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change ⁅(T : P.k), (x : P.k)⁆ = α.1 T • (x : P.k)
      exact C.compactRootSpace_lie_eq_smul α.1.toLinear x.property T
    rw [he, map_smul, LinearMap.trace_id, finrank_compactRootSpace α, Nat.cast_one, smul_eq_mul, mul_one]
  change LinearMap.trace ℂ U A = _
  rw [← LinearMap.trace_conj' A e, hcomp,
    LinearMap.trace_eq_sum_trace_restrict_of_eq_biSup (N := R) (S) hind hF
      Q.compactRadicalSubspace C.compactRadical_eq_iSup_roots hU]
  exact Finset.sum_congr rfl (fun α _ ↦ htrace α)

/-- A compact root has positive parabolic degree exactly when it is positive
and its grading evaluation is nonzero. -/
theorem compactPositive_grading_pos_iff (α : D.h.root) :
    0 < (α.1 C.compactGrading).re ↔
      0 < (α.1 D.positiveElement).re ∧ α.1 C.compactGrading ≠ 0 := by
  constructor
  · intro hg
    refine ⟨?_, fun hz ↦ by simp only [hz, Complex.zero_re, lt_irrefl] at hg⟩
    by_contra hn
    have hn' : (α.1 D.positiveElement).re < 0 :=
      lt_of_le_of_ne (le_of_not_gt hn) (D.regular α)
    obtain ⟨β,hβ⟩ := exists_opposite_compactRoot α
    have hneg (H : D.h) : β.1 H = -α.1 H := LinearMap.congr_fun hβ H
    have hp : 0 < (β.1 D.positiveElement).re := by
      rw [hneg,Complex.neg_re]
      exact neg_pos.mpr hn'
    have hnon := C.compactRoot_grading_nonnegative β hp
    rw [hneg,Complex.neg_re] at hnon
    exact hg.not_ge (neg_nonneg.mp hnon)
  · rintro ⟨hp, hn⟩
    exact lt_of_le_of_ne (C.compactRoot_grading_nonnegative α hp)
      (fun h ↦ hn (Complex.ext h.symm (C.compactRoot_grading_real α)))

/-- Twice the ambient compact half-sum is the sum of twice the Levi compact
half-sum and the trace of the compact radical action on the compact Cartan. -/
theorem two_smul_rhoCompact_eq_levi_add_compactRadicalTrace (T : D.h) :
    ((2 : ℕ) • D.rho) T = ((2 : ℕ) • C.leviRhoCompact) T +
      Q.compactRadicalTrace C.ambientPoints C.leviPoints (C.tangent T) := by
  rw [C.compactRadical_trace_cartan]
  have hhalf (x : C.Weight) : (2 : ℕ) • ((1 / 2 : ℂ) • x) = x := by module
  unfold CompactWeightData.rho leviRhoCompact
  rw [hhalf, hhalf]
  simp only [LinearMap.sum_apply, Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro α _
  by_cases hp : 0 < (α.1 D.positiveElement).re <;>
    by_cases hz : α.1 C.compactGrading = 0 <;> simp [C.compactPositive_grading_pos_iff, hp, hz]


/-- The shift by the noncompact determinant changes the compact norm
argument by twice the restricted nilradical half-sum. -/
theorem shifted_compact_weight_eq (μ ξ : C.Weight) (hshift : μ = ξ + C.noncompactShift) :
    ξ + (2 : ℕ) • C.leviRhoCompact =
      μ + (2 : ℕ) • D.rho - (2 : ℕ) • (Q.rhoU.comp C.includeCompact) := by
  ext T
  have hc := C.two_smul_rhoCompact_eq_levi_add_compactRadicalTrace T
  have hd := Q.determinantTrace_eq_compactRadicalTrace_add C.ambientPoints C.leviPoints (C.tangent T)
  have hi : Q.leviPair.inclusion (C.tangent T) =
      LieSubalgebra.inclusion Q.cartan_le_levi (C.includeCompact T) :=
    Subtype.ext ((C.tangent_eq T).trans (C.include_eq T).symm)
  have hdet : Q.determinantTrace (Q.leviPair.inclusion (C.tangent T)) =
      2 * Q.rhoU (C.includeCompact T) := by
    rw [← Q.leviRhoUCharacter_restrict, ← hi]
    change Q.determinantTrace (Q.leviPair.inclusion (C.tangent T)) =
      2 * ((1 / 2 : ℂ) * Q.determinantTrace (Q.leviPair.inclusion (C.tangent T)))
    ring
  rw [hdet] at hd
  have hs := LinearMap.congr_fun hshift T
  change μ T = ξ T + C.noncompactShift T at hs
  change 2 * Q.rhoU (C.includeCompact T) =
    Q.compactRadicalTrace C.ambientPoints C.leviPoints (C.tangent T) + C.noncompactShift T at hd
  simp only [two_nsmul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply] at hc ⊢
  linear_combination -hs - hc + hd

/-- The Levi chamber normalization of Theorem 2.3 follows from the
ambient normalization and the noncompact determinant shift. -/
theorem isLeviLambdaA_of_weightShift (μ ξ lambdaA : C.Weight)
    (hlambda : C.IsLambdaA μ lambdaA) (hcontains : C.ContainsLambdaAParabolic lambdaA)
    (hshift : μ = ξ + C.noncompactShift) :
    C.IsLeviLambdaA ξ (lambdaA - Q.rhoU.comp C.includeCompact) := by
  let w := Q.rhoU.comp C.includeCompact
  let roots : Q.C.h.root → Prop := fun α ↦ (α.1 Q.grading).re = 0
  have hreal := C.isRealWeight_rhoU
  have hortho := C.weightForm_rhoU_root_eq_zero
  have he := C.shifted_compact_weight_eq μ ξ hshift
  change C.Dominant roots (ξ + (2 : ℕ) • C.leviRhoCompact) ∧
    C.IsProjection roots (ξ + (2 : ℕ) • C.leviRhoCompact - C.rho roots) (lambdaA - w)
  constructor
  · rw [he]
    refine ⟨?_, ?_⟩
    · intro T Y hY
      change (((μ + (2 : ℕ) • D.rho) - (2 : ℕ) • w) T).im = 0
      have hw : ((2 : ℕ) • w) T = w T + w T := by rw [two_nsmul, LinearMap.add_apply]
      rw [LinearMap.sub_apply, hw, Complex.sub_im, Complex.add_im, hlambda.1.1 T Y hY,
        show (w T).im = 0 from hreal T Y hY, add_zero, sub_zero]
    · intro α hα hp
      change 0 ≤ D.weightForm (μ + (2 : ℕ) • D.rho - (2 : ℕ) • w) (C.root α)
      have hw : D.weightForm ((2 : ℕ) • w) (C.root α) = 0 := by
        rw [two_nsmul, map_add, LinearMap.add_apply,
          show D.weightForm w (C.root α) = 0 from hortho α hα, add_zero]
      rw [map_sub, LinearMap.sub_apply, hw, sub_zero]
      exact hlambda.1.2 α trivial hp
  · have hr := C.rho_eq_leviRho_add_rhoU hlambda.2.1 hcontains
    have harg : ξ + (2 : ℕ) • C.leviRhoCompact - C.rho roots =
        (μ + (2 : ℕ) • D.rho - C.rho (fun _ ↦ True)) - w := by
      rw [he, hr]
      change μ + (2 : ℕ) • D.rho - (2 : ℕ) • w - C.rho roots =
        μ + (2 : ℕ) • D.rho - (C.rho roots + w) - w
      abel
    rw [harg]
    exact C.isProjection_shiftedLeviChamber _ _ w hlambda.2 hcontains hreal hortho

end ClassicalFPP.BottomLayerCartan
