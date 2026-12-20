import ClassicalFPP.LeviChamberProjection
import ClassicalFPP.CartanHermitianForm
import ClassicalFPP.CompactCorootBracket
import ClassicalFPP.ParabolicLeviReductive
import ClassicalFPP.ParabolicPolynomialHermitianFamily
import ClassicalFPP.SectionSixSplitRho

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate Classical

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
local notation "θ" => complexificationLieEquiv P.theta
local notation "c₀" => complexificationConjugation g₀
local notation "Φ" => Q.C.h.root
local notation "R" => Q.C.rootSystem
local notation "i" => C.includeCompact
local notation "p" => C.projectCompact
local notation "ω" => Q.rhoU.comp C.includeCompact

omit [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] in
private theorem conjugation_eq_neg_of_imaginary (x : 𝔤) (Y : P.kReal)
    (h : x = Complex.I ⊗ₜ[ℝ] (Y : g₀)) : c₀ x = -x := by
  rw [h, complexificationConjugation_tmul, Complex.conj_I, TensorProduct.neg_tmul]

/-- The nilradical half-sum is real on the imaginary compact-real Cartan. -/
theorem isRealWeight_rhoU : C.IsRealWeight ω := by
  intro T Y hT
  let H := LieSubalgebra.inclusion Q.cartan_le_levi (i T)
  have hH : Q.leviConjugation H = -H := by
    apply Subtype.ext
    change c₀ ((i T : Q.C.h) : 𝔤) = -((i T : Q.C.h) : 𝔤)
    exact conjugation_eq_neg_of_imaginary _ Y ((C.include_eq T).trans hT)
  have hz := Q.leviRhoUCharacter_conjugation H
  rw [hH, map_neg, neg_inj] at hz
  change (Q.rhoU (i T)).im = 0
  rw [← Q.leviRhoUCharacter_restrict]
  exact Complex.conj_eq_iff_im.mp hz.symm

/-- The adjoint action of an imaginary compact-real element has real eigenvalues. -/
theorem compactImaginary_adjoint_eigenvalue_real (x : 𝔤) (Y : P.kReal)
    (hx : x ∈ P.k) (hY : x = Complex.I ⊗ₜ[ℝ] (Y : g₀))
    (v : 𝔤) (hv : v ≠ 0) (z : ℂ) (he : ⁅x, v⁆ = z • v) : z.im = 0 := by
  have hadj : P.cartanHermitianForm ⁅x, v⁆ v = P.cartanHermitianForm v ⁅x, v⁆ := by
    rw [P.cartanHermitianForm_eq, P.cartanHermitianForm_eq, LieHom.map_lie,
      conjugation_eq_neg_of_imaginary x Y hY, neg_lie, LieEquiv.map_lie,
      P.complexificationTheta_fixed hx]
    simpa only [map_neg, LinearMap.neg_apply, neg_neg] using
      LieModule.traceForm_apply_lie_apply' ℂ 𝔤 𝔤 x (c₀ v) (θ v)
  rw [he] at hadj
  have hz : star z * P.cartanHermitianForm v v = z * P.cartanHermitianForm v v := by
    simpa only [map_smulₛₗ, map_smul, LinearMap.smul_apply, smul_eq_mul,
      RingHom.id_apply, starRingEnd_apply] using hadj
  have hv' : P.cartanHermitianForm v v ≠ 0 := by
    intro h0
    have hpos := P.cartanHermitianForm_positive v hv
    rw [h0, Complex.zero_re] at hpos
    exact lt_irrefl _ hpos
  exact Complex.conj_eq_iff_im.mp (mul_right_cancel₀ hv' hz)

/-- Each restricted full root is real on the imaginary compact-real Cartan. -/
theorem isRealWeight_root (α : Φ) : C.IsRealWeight (C.root α) := by
  intro T Y hT
  obtain ⟨v, hv, hv0⟩ := α.1.exists_ne_zero
  change (α.1 (i T)).im = 0
  have hk : ((i T : Q.C.h) : 𝔤) ∈ P.k := (C.include_eq T).symm ▸ (T : P.k).property
  exact compactImaginary_adjoint_eigenvalue_real _ Y hk ((C.include_eq T).trans hT)
    v hv0 _ (IsKilling.lie_eq_smul_of_mem_rootSpace hv (i T))

private theorem theta_eq_compact_projection (H : Q.C.h) :
    θ (H : 𝔤) = (2 : ℂ) • ((i (p H) : Q.C.h) : 𝔤) - (H : 𝔤) := by
  rw [C.include_eq, C.project_eq]
  change θ (H : 𝔤) = (2 : ℂ) • ((1 / 2 : ℂ) • ((H : 𝔤) + θ (H : 𝔤))) - (H : 𝔤)
  rw [smul_smul, show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_smul, add_sub_cancel_left]

/-- The Cartan involution restricted to the chosen full Cartan. -/
def thetaCartan : Q.C.h →ₗ[ℂ] Q.C.h := (2 : ℂ) • ((i).comp p) - LinearMap.id

private theorem thetaCartan_coe (H : Q.C.h) :
    (C.thetaCartan H : 𝔤) = θ (H : 𝔤) := (C.theta_eq_compact_projection H).symm

theorem thetaCartan_involutive : Function.Involutive C.thetaCartan := by
  intro H
  apply Subtype.ext
  rw [C.thetaCartan_coe, C.thetaCartan_coe]
  exact SectionSix.parabolic_complexTheta_involutive (P := P) _

private theorem thetaCartan_grading : C.thetaCartan Q.grading = Q.grading := by
  apply Subtype.ext
  rw [C.thetaCartan_coe]
  exact SectionSix.parabolic_complexTheta_grading Q

private theorem rhoU_comp_compact_projection :
    (ω).comp p = Q.rhoU := by
  apply LinearMap.ext
  intro H
  let j := LieSubalgebra.inclusion Q.cartan_le_levi
  have hj : j (C.thetaCartan H) = SectionSix.parabolicLeviThetaEquiv Q (j H) :=
    Subtype.ext (C.thetaCartan_coe H)
  have he : Q.rhoU (C.thetaCartan H) = Q.rhoU H := by
    rw [← Q.leviRhoUCharacter_restrict, hj, SectionSix.parabolic_halfTrace_cartan_invariant,
      Q.leviRhoUCharacter_restrict]
  simp only [thetaCartan, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.id_apply, map_sub, map_smul, smul_eq_mul] at he
  change Q.rhoU (i (p H)) = Q.rhoU H
  linear_combination he / 2

private theorem exists_thetaRoot (α : Φ) : ∃ β : Φ,
    (R).root β = ((R).root α).comp C.thetaCartan := by
  obtain ⟨v, hv, hv0⟩ := α.1.exists_ne_zero
  let f := ((R).root α).comp C.thetaCartan
  have hvθ : θ v ≠ 0 := fun h ↦ hv0 ((θ).injective (h.trans (map_zero θ).symm))
  have hw : θ v ∈ rootSpace Q.C.h (f : Q.C.h → ℂ) := by
    apply LieModule.weightSpace_le_genWeightSpace
    apply (LieModule.mem_weightSpace _ _).mpr
    intro T
    change ⁅(T : 𝔤), θ v⁆ = f T • θ v
    have h := congrArg θ (IsKilling.lie_eq_smul_of_mem_rootSpace hv (C.thetaCartan T))
    change θ ⁅(C.thetaCartan T : 𝔤), v⁆ = θ (f T • v) at h
    rw [LieEquiv.map_lie, C.thetaCartan_coe,
      SectionSix.parabolic_complexTheta_involutive (P := P) (T : 𝔤), map_smul] at h
    exact h
  have hf : (f : Q.C.h → ℂ) ≠ 0 := by
    intro h0
    apply Q.C.h.isNonZero_coe_root α
    funext H
    have he := congrFun h0 (C.thetaCartan H)
    change α.1 (C.thetaCartan (C.thetaCartan H)) = 0 at he
    rwa [C.thetaCartan_involutive H] at he
  let χ : LieModule.Weight ℂ Q.C.h 𝔤 := ⟨f, fun h ↦ hvθ (by simpa only [h, LieSubmodule.mem_bot] using hw)⟩
  have hn : χ.IsNonZero := by
    change (f : Q.C.h → ℂ) ≠ 0
    exact hf
  exact ⟨⟨χ, by simpa only [LieSubalgebra.root, Finset.mem_filter, Finset.mem_univ, true_and] using hn⟩, rfl⟩

private theorem rhoU_coroot_eq_zero (α : Φ) (hα : (α.1 Q.grading).re = 0) :
    Q.rhoU ((R).coroot α) = 0 := by
  have hz : α.1 Q.grading = 0 := Complex.ext hα (Q.grading_real α)
  obtain ⟨e, f, hef⟩ := ClassicalFPP.canonicalCoroot_bracket Q.C.h α
  have he : (e : 𝔤) ∈ Q.l :=
    Q.mem_levi_iff_grading_lie_eq_zero.mpr (by
      have h := IsKilling.lie_eq_smul_of_mem_rootSpace e.property Q.grading
      change ⁅(Q.grading : 𝔤), (e : 𝔤)⁆ = α.1 Q.grading • (e : 𝔤) at h
      rw [hz, zero_smul] at h
      exact h)
  have hf : (f : 𝔤) ∈ Q.l :=
    Q.mem_levi_iff_grading_lie_eq_zero.mpr (by
      have h := IsKilling.lie_eq_smul_of_mem_rootSpace f.property Q.grading
      change ⁅(Q.grading : 𝔤), (f : 𝔤)⁆ = (-α.1 Q.grading) • (f : 𝔤) at h
      rw [hz, neg_zero, zero_smul] at h
      exact h)
  let eL : Q.l := ⟨e, he⟩
  let fL : Q.l := ⟨f, hf⟩
  have hbr : ⁅eL, fL⁆ = LieSubalgebra.inclusion Q.cartan_le_levi ((R).coroot α) :=
    Subtype.ext hef
  rw [← Q.leviRhoUCharacter_restrict, ← hbr, LieHom.map_lie]
  change Q.leviRhoUCharacter eL * Q.leviRhoUCharacter fL -
    Q.leviRhoUCharacter fL * Q.leviRhoUCharacter eL = 0
  ring

private theorem form_rhoU_root_eq_zero (α : Φ) (hα : (α.1 Q.grading).re = 0) :
    C.form.form Q.rhoU ((R).root α) = 0 := by
  have hr : (R).reflection α Q.rhoU = Q.rhoU := by
    rw [RootPairing.reflection_apply]
    change Q.rhoU - Q.rhoU ((R).coroot α) • (R).root α = Q.rhoU
    rw [rhoU_coroot_eq_zero α hα, zero_smul, sub_zero]
  have h := C.form.isOrthogonal_reflection α Q.rhoU ((R).root α)
  rw [hr, RootPairing.reflection_apply_self, map_neg] at h
  exact neg_eq_self.mp h

/-- In the compact weight form the restricted nilradical half-sum is
orthogonal to every restricted Levi root. -/
theorem weightForm_rhoU_root_eq_zero (α : Φ) (hα : (α.1 Q.grading).re = 0) :
    D.weightForm ω (C.root α) = 0 := by
  obtain ⟨β, hβ⟩ := C.exists_thetaRoot α
  have hb : (β.1 Q.grading).re = 0 := by
    change ((R).root β Q.grading).re = 0
    rw [hβ, LinearMap.comp_apply, C.thetaCartan_grading]
    exact hα
  have hr : (C.root α).comp p = (1 / 2 : ℂ) • ((R).root α + (R).root β) := by
    apply LinearMap.ext
    intro H
    rw [hβ]
    change (R).root α (i (p H)) = (1 / 2 : ℂ) *
      ((R).root α H + (R).root α (C.thetaCartan H))
    have ht : C.thetaCartan H = (2 : ℂ) • i (p H) - H := rfl
    rw [ht, map_sub, map_smul, smul_eq_mul]
    ring
  rw [C.form_agrees _ _ C.isRealWeight_rhoU (C.isRealWeight_root α),
    C.rhoU_comp_compact_projection, hr, map_smul, map_add, C.form_rhoU_root_eq_zero α hα,
    C.form_rhoU_root_eq_zero β hb, add_zero, smul_zero, Complex.zero_re]


/-- Restriction of every full root to the compact Cartan is nonzero. -/
theorem root_restrict_ne_zero (α : Φ) : C.root α ≠ 0 := by
  let _ : IsAddTorsionFree 𝔤 := .of_isTorsionFree ℂ 𝔤
  intro hz
  obtain ⟨x, hx, hx0⟩ := α.1.exists_ne_zero
  let y := x + θ x
  have hy : θ y = y := by
    dsimp only [y]
    rw [map_add, SectionSix.parabolic_complexTheta_involutive (P := P) x, add_comm]
  have yk : y ∈ P.k := by
    obtain ⟨a, ha, b, hb, h⟩ := Submodule.mem_sup.mp
      (show y ∈ P.k.toSubmodule ⊔ P.p from by rw [P.isCompl_k_p.sup_eq_top]; trivial)
    have he : a + -b = a + b := by
      have hθ := congrArg θ h
      rwa [map_add, P.complexificationTheta_fixed ha, P.complexificationTheta_neg hb, hy, ← h] at hθ
    have hb0 := neg_eq_self.mp (add_left_cancel he)
    rw [← h, hb0, add_zero]
    exact ha
  let yK : P.k := ⟨y, yk⟩
  have yh : yK ∈ D.h := by
    rw [← LieSubalgebra.IsCartanSubalgebra.self_normalizing (H := D.h)]
    apply (D.h.mem_normalizer_iff yK).mpr
    intro z hz'
    let Z : D.h := ⟨z, hz'⟩
    have he : α.1 (i Z) = 0 := LinearMap.congr_fun hz Z
    have hx' := IsKilling.lie_eq_smul_of_mem_rootSpace hx (i Z)
    change ⁅((i Z : Q.C.h) : 𝔤), x⁆ = α.1 (i Z) • x at hx'
    rw [C.include_eq, he, zero_smul] at hx'
    change ⁅(z : 𝔤), x⁆ = 0 at hx'
    have hy' := congrArg θ hx'
    rw [LieEquiv.map_lie, P.complexificationTheta_fixed z.property, map_zero] at hy'
    have hh : ⁅z, yK⁆ = 0 := by
      apply Subtype.ext
      change ⁅(z : 𝔤), x + θ x⁆ = 0
      rw [LieRing.lie_add (z : 𝔤) x (θ x), hx', hy', add_zero]
    rw [← lie_skew, hh, neg_zero]
    exact D.h.zero_mem
  let Y := i ⟨yK, yh⟩
  have hY : (Y : 𝔤) = y := C.include_eq ⟨yK, yh⟩
  obtain ⟨H, hH⟩ : ∃ H : Q.C.h, α.1 H ≠ 0 := by
    by_contra! h
    exact Q.C.h.isNonZero_coe_root α (funext h)
  have hxH := IsKilling.lie_eq_smul_of_mem_rootSpace hx H
  change ⁅(H : 𝔤), x⁆ = α.1 H • x at hxH
  have hyH := congrArg θ (IsKilling.lie_eq_smul_of_mem_rootSpace hx (C.thetaCartan H))
  change θ ⁅(C.thetaCartan H : 𝔤), x⁆ = θ (α.1 (C.thetaCartan H) • x) at hyH
  rw [LieEquiv.map_lie, C.thetaCartan_coe,
    SectionSix.parabolic_complexTheta_involutive (P := P) (H : 𝔤), map_smul] at hyH
  have hθH : α.1 (C.thetaCartan H) = -α.1 H := by
    have he : α.1 (i (p H)) = 0 := LinearMap.congr_fun hz (p H)
    change (α.1.toLinear) (C.thetaCartan H) = -α.1 H
    simp only [thetaCartan, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.id_apply, map_sub, map_smul, LieModule.Weight.toLinear_apply, he, smul_zero, zero_sub]
  rw [hθH] at hyH
  have hzY : ⁅(H : 𝔤), y⁆ = 0 := by
    rw [← hY]
    exact congrArg Subtype.val (LieModule.IsTrivial.trivial H Y)
  change ⁅(H : 𝔤), x + θ x⁆ = 0 at hzY
  rw [LieRing.lie_add (H : 𝔤) x (θ x), hxH, hyH, neg_smul, ← sub_eq_add_neg, ← smul_sub] at hzY
  have hfix := sub_eq_zero.mp ((smul_eq_zero.mp hzY).resolve_left hH)
  rw [← hfix, hxH, neg_smul] at hyH
  exact hx0 ((smul_eq_zero.mp (neg_eq_self.mp hyH.symm)).resolve_left hH)

/-- Pullback by the Cartan involution permutes the roots of the full Cartan. -/
def thetaRootPerm : Equiv.Perm Φ := by
  let f := fun α ↦ (C.exists_thetaRoot α).choose
  have hf (α : Φ) : (R).root (f α) = ((R).root α).comp C.thetaCartan :=
    (C.exists_thetaRoot α).choose_spec
  refine Function.Involutive.toPerm f fun α ↦ (R).root.injective ?_
  apply LinearMap.ext
  intro H
  rw [hf, LinearMap.comp_apply, hf, LinearMap.comp_apply, C.thetaCartan_involutive]

theorem thetaRootPerm_weight (α : Φ) :
    (R).root (C.thetaRootPerm α) = ((R).root α).comp C.thetaCartan :=
  (C.exists_thetaRoot α).choose_spec

/-- The Cartan involution fixes the inclusion of the compact Cartan. -/
theorem thetaCartan_include (T : D.h) : C.thetaCartan (i T) = i T := by
  apply Subtype.ext
  rw [C.thetaCartan_coe, C.include_eq, P.complexificationTheta_fixed (T : P.k).property]

/-- The two roots have the same weight on the compact Cartan. -/
theorem root_thetaRootPerm (α : Φ) : C.root (C.thetaRootPerm α) = C.root α := by
  ext T
  change (R).root (C.thetaRootPerm α) (i T) = (R).root α (i T)
  rw [C.thetaRootPerm_weight, LinearMap.comp_apply, C.thetaCartan_include]

/-- The Cartan involution preserves the chosen full positive system. -/
theorem thetaRootPerm_isPos_iff (α : Φ) :
    Q.C.rootBase.IsPos (C.thetaRootPerm α) ↔ Q.C.rootBase.IsPos α := by
  rw [C.positive_full _ (C.root_restrict_ne_zero _), C.positive_full _ (C.root_restrict_ne_zero _)]
  change 0 < (C.root (C.thetaRootPerm α) C.positiveElement).re ↔
    0 < (C.root α C.positiveElement).re
  rw [C.root_thetaRootPerm]

/-- The Cartan involution preserves the parabolic grading of every root. -/
theorem thetaRootPerm_grade (α : Φ) :
    (C.thetaRootPerm α).1 Q.grading = α.1 Q.grading := by
  change (R).root (C.thetaRootPerm α) Q.grading = (R).root α Q.grading
  rw [C.thetaRootPerm_weight, LinearMap.comp_apply, C.thetaCartan_grading]

/-- Every root of the full Cartan is nonzero on the compact Cartan, so
the chosen regular compact element is also regular in the full Cartan. -/
theorem compactPositive_full_regular (α : Φ) :
    (α.1 (i C.positiveElement)).re ≠ 0 := C.regular α (C.root_restrict_ne_zero α)



/-- The compact Cartan projection is a retraction of its inclusion. -/
theorem projectCompact_include (T : D.h) : p (i T) = T := by
  apply Subtype.ext
  apply Subtype.ext
  rw [C.project_eq, C.include_eq]
  change (1 / 2 : ℂ) • (((T : P.k) : 𝔤) + θ ((T : P.k) : 𝔤)) = ((T : P.k) : 𝔤)
  rw [P.complexificationTheta_fixed (T : P.k).property, ← two_smul ℂ, smul_smul,
    show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]

/-- On the full Cartan, the Cartan involution carries each coroot to
the coroot of the corresponding root. -/
theorem thetaCartan_coroot (α : Φ) :
    C.thetaCartan ((R).coroot α) = (R).coroot (C.thetaRootPerm α) := by
  let d := IsKilling.cartanEquivDual Q.C.h
  let v := d.symm α.1.toLinear
  let β := C.thetaRootPerm α
  have hβ : (R).root β = ((R).root α).comp C.thetaCartan := C.thetaRootPerm_weight α
  have hv : d.symm β.1.toLinear = C.thetaCartan v := by
    apply d.injective
    rw [d.apply_symm_apply]
    apply LinearMap.ext
    intro H
    change β.1 H = killingForm ℂ 𝔤 (C.thetaCartan v : 𝔤) (H : 𝔤)
    have h := LinearMap.congr_fun (d.apply_symm_apply α.1.toLinear) (C.thetaCartan H)
    change killingForm ℂ 𝔤 (v : 𝔤) (C.thetaCartan H : 𝔤) = α.1 (C.thetaCartan H) at h
    have hk := killingForm_of_equiv_apply θ (v : 𝔤) (C.thetaCartan H : 𝔤)
    rw [C.thetaCartan_coe, SectionSix.parabolic_complexTheta_involutive (P := P) (H : 𝔤),
      ← C.thetaCartan_coe] at hk
    change (R).root β H = _
    rw [hβ, LinearMap.comp_apply, hk]
    rw [C.thetaCartan_coe] at h
    exact h.symm
  have ht : β.1 (C.thetaCartan v) = α.1 v := by
    change (R).root β (C.thetaCartan v) = _
    rw [hβ, LinearMap.comp_apply, C.thetaCartan_involutive]
    rfl
  change C.thetaCartan (IsKilling.coroot α.1) = IsKilling.coroot β.1
  unfold IsKilling.coroot
  change C.thetaCartan (2 • (α.1 v)⁻¹ • v) =
    2 • (β.1 (d.symm β.1.toLinear))⁻¹ • (d.symm β.1.toLinear)
  rw [map_nsmul, map_smul, hv, ht]

/-- The Cartan involution as an automorphism of the full root pairing. -/
def thetaRootPairingAut : RootPairing.Aut (R) where
  weightMap :=
    { toFun := fun μ ↦ μ.comp C.thetaCartan
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  coweightMap := C.thetaCartan
  indexEquiv := C.thetaRootPerm
  weight_coweight_transpose := by ext H μ; rfl
  root_weightMap := funext (fun α ↦ (C.thetaRootPerm_weight α).symm)
  coroot_coweightMap := by
    funext α
    change C.thetaCartan ((R).coroot α) = (R).coroot (C.thetaRootPerm.symm α)
    rw [C.thetaCartan_coroot]
    have hf : Function.Involutive C.thetaRootPerm := by
      intro β
      apply (R).root.injective
      ext H
      rw [C.thetaRootPerm_weight, LinearMap.comp_apply, C.thetaRootPerm_weight,
        LinearMap.comp_apply, C.thetaCartan_involutive]
    have h := C.thetaRootPerm.symm_apply_apply (C.thetaRootPerm α)
    rw [hf α] at h
    exact congrArg (R).coroot h.symm
  bijective_weightMap := by
    apply Function.Involutive.bijective
    intro μ
    ext H
    change μ (C.thetaCartan (C.thetaCartan H)) = μ H
    rw [C.thetaCartan_involutive]
  bijective_coweightMap := C.thetaCartan_involutive.bijective

/-- The chosen full positive half-sum is fixed by the Cartan involution. -/
theorem rho_comp_thetaCartan : Q.C.rho.comp C.thetaCartan = Q.C.rho := by
  have hρ : Q.C.rho = (1 / 2 : ℂ) •
      ∑ α ∈ Finset.univ.filter (fun α : Φ ↦ Q.C.rootBase.IsPos α), (R).root α := by
    unfold PositiveCartan.rho
    congr 1
    exact Finset.sum_congr (Finset.filter_congr fun α _ ↦ (Q.C.rootBase_isPos_iff α).symm) (fun _ _ ↦ rfl)
  apply LinearMap.ext
  intro H
  rw [hρ]
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply, Finset.sum_filter]
  congr 1
  exact Fintype.sum_equiv C.thetaRootPerm _ _ fun α ↦ by
    rw [C.thetaRootPerm_isPos_iff, C.thetaRootPerm_weight]
    by_cases h : Q.C.rootBase.IsPos α <;> simp only [h, if_true, if_false, LinearMap.comp_apply, LinearMap.zero_apply]

/-- Extension of a restricted root by the compact projection is the mean
of the two full roots interchanged by the Cartan involution. -/
theorem root_comp_projectCompact (α : Φ) :
    (C.root α).comp p = (1 / 2 : ℂ) • ((R).root α + (R).root (C.thetaRootPerm α)) := by
  apply LinearMap.ext
  intro H
  rw [C.thetaRootPerm_weight]
  change (R).root α (i (p H)) = (1 / 2 : ℂ) *
    ((R).root α H + (R).root α (C.thetaCartan H))
  have ht : C.thetaCartan H = (2 : ℂ) • i (p H) - H := rfl
  rw [ht, map_sub, map_smul, smul_eq_mul]
  ring

end ClassicalFPP.BottomLayerCartan
