import ClassicalFPP.ComplementaryLieSpan
import ClassicalFPP.DegreeZeroHigherTypeLift
import ClassicalFPP.DegreeZeroParabolicIdeals
import ClassicalFPP.CompactHighestGrading

noncomputable section

set_option maxHeartbeats 800000

open LieAlgebra LieModule CategoryTheory Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.Representations ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "ρ" => Q.restriction.toCoalgHom
variable (hdeg : Q.degree = 0) (Z : Representations.{u} Q.leviPair)

local notation "L" => Q.normalizedLevi Z
local notation "iL" => LieSubalgebra.inclusion
  (Q.compactLie_le_levi_of_degree_zero C.ambientPoints hdeg)
local notation:max "T" δ:arg => P.compactTypeGKModule C.ambientPoints δ



private theorem degreeZero_typeHom_intertwines
    (δ : CompactType A₀)
    (f : letI := corestrictRationalComodule (ρ) δ.action
      letI := (L).coaction
      Hom ℂ B (Fin δ.dim → ℂ) (L).V)
    (x : P.k) (v : Fin δ.dim → ℂ) :
    letI := corestrictRationalComodule (ρ) δ.action
    letI := (L).coaction
    f.toLinearMap ((T δ).action x v) = (L).action (iL x) (f.toLinearMap v) := by
  letI := corestrictRationalComodule (ρ) δ.action
  letI := (L).coaction
  have hρ : Function.Bijective Q.restriction :=
    ⟨Q.restriction_injective_of_degree_zero C.ambientPoints C.ambientConnected hdeg,
      Q.restriction_surjective⟩
  obtain ⟨t, hx⟩ := Q.compactLieAtLeviGroup_full_of_restriction_bijective C.ambientPoints hρ x
  have hxt : Q.leviPair.inclusion t = iL x := by
    apply Subtype.ext
    exact (DFunLike.congr_fun Q.levi_inclusion t).trans
      ((DFunLike.congr_fun (Q.compactLieAtLeviGroup_inclusion C.ambientPoints) t).symm.trans
        (congrArg Subtype.val hx))
  have hT : (T δ).action x v = lieAction (Fin δ.dim → ℂ) t v :=
    hx ▸ C.corestricted_compactType_differential δ t v
  have hL : (L).action (iL x) (f.toLinearMap v) = lieAction (L).V t (f.toLinearMap v) :=
    hxt ▸ LinearMap.congr_fun ((L).differential t) (f.toLinearMap v)
  rw [hT, hL]
  exact (differential_natural t f v).symm

variable {I J : LieIdeal ℂ (ℂ ⊗[ℝ] g₀)}
  (hlevi : Q.l.toSubmodule = (I.toSubmodule ⊓ P.k.toSubmodule) ⊔ J.toSubmodule)
  (hIJ : ∀ x ∈ I, ∀ y ∈ J, ⁅x, y⁆ = 0)

include hlevi hIJ in
private theorem hasEigenvalue_degreeZero_type_iff
    (hZ : Z.IsIrreducible) (δ : CompactType A₀)
    (f : letI := corestrictRationalComodule (ρ) δ.action
      letI := (L).coaction
      Hom ℂ B (Fin δ.dim → ℂ) (L).V)
    (hf : letI := corestrictRationalComodule (ρ) δ.action
      letI := (L).coaction
      f.toLinearMap ≠ 0)
    (H : P.k) (hH : (H : 𝔤) ∈ I) (z : ℂ) :
    ((P.compactTypePairLift C.ambientPoints δ).action H).HasEigenvalue z ↔
      ((L).action (iL H)).HasEigenvalue z := by
  let K := (I.toLieSubalgebra ⊓ P.k).comap Q.l.incl
  let J' := J.toLieSubalgebra.comap Q.l.incl
  let a : K →ₗ⁅ℂ⁆ P.k :=
    { toFun := fun x ↦ ⟨((x : Q.l) : 𝔤), x.property.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := fun {_ _} ↦ rfl }
  let x : K := ⟨iL H, hH, H.property⟩
  have hk : K.toSubmodule ⊔ J'.toSubmodule = ⊤ := by
    apply top_unique
    intro y _
    have hym : (y : 𝔤) ∈ Q.l.toSubmodule := y.property
    rw [hlevi] at hym
    obtain ⟨i, hi, j, hj, hij⟩ := Submodule.mem_sup.mp hym
    let yi : Q.l := iL ⟨i, hi.2⟩
    let yj : Q.l := ⟨j, by
      change j ∈ Q.l.toSubmodule
      rw [hlevi]
      exact Submodule.mem_sup_right hj⟩
    exact Submodule.mem_sup.mpr ⟨yi, hi, yj, hj, Subtype.ext hij⟩
  have hc : ∀ x ∈ K, ∀ y ∈ J', ⁅x, y⁆ = 0 :=
    fun x hx y hy ↦ Subtype.ext (hIJ x hx.1 y hy)
  have ha (y : K) : iL (a y) = (y : Q.l) := Subtype.ext rfl
  have hL : (L).IsIrreducible := Z.isIrreducible_twistCharacter hZ _ _ _ _ _ _
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) := Q.compactLeviTangent_finiteDimensional
  letI := LieRingModule.compLieHom (L).V (L).action
  letI := LieModule.compLieHom (L).V (L).action
  letI := (L).lieIrreducible_of_connected C.leviPoints C.leviConnected hL
  let Y := P.compactTypePairLift C.ambientPoints δ
  let e : Y.V ≃ₗ[ℂ] (Fin δ.dim → ℂ) := ULift.moduleEquiv
  letI : FiniteDimensional ℂ Y.V := Module.Finite.equiv e.symm
  letI := δ.action
  letI := transport δ.action e
  letI := corestrictRationalComodule (ρ) δ.action
  letI := (L).coaction
  let F := f.toLinearMap.comp e.toLinearMap
  have hF (y : P.k) (v : Y.V) : F (Y.action y v) = (L).action (iL y) (F v) := by
    have he : e (Y.action y v) = (T δ).action y (e v) :=
      (differential_natural (P.compactTangentEquiv y) (transportHom δ.action e) v).symm
    exact (congrArg f.toLinearMap he).trans (C.degreeZero_typeHom_intertwines hdeg Z δ f y (e v))
  have hinter (y : K) (v : Y.V) : F ((Y.action.comp a) y v) = ⁅(y : Q.l), F v⁆ := by
    change F (Y.action (a y) v) = (L).action (y : Q.l) (F v)
    rw [← ha y]
    exact hF (a y) v
  have hfinj : Function.Injective f := by
    let O := corestrictSubcomoduleOrderIso (ρ)
      (Q.restriction_injective_of_degree_zero C.ambientPoints C.ambientConnected hdeg) δ.action
    have hs : ∀ S : TauCeti.Subcomodule ℂ B (Fin δ.dim → ℂ), S = ⊥ ∨ S = ⊤ := by
      intro S
      rcases δ.simple.2 (O.symm S) with h | h
      · exact Or.inl (by simpa only [O.apply_symm_apply, O.map_bot] using congrArg O h)
      · exact Or.inr (by simpa only [O.apply_symm_apply, O.map_top] using congrArg O h)
    exact simple_hom_injective (corestrictRationalComodule (ρ) δ.action) (L).coaction hs f hf
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := F v)
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun hy ↦
      hv.2 ((hfinj.comp e.injective) (hy.trans F.map_zero.symm))⟩
    exact (hF H v).symm.trans ((congrArg F hv.apply_eq_smul).trans (F.map_smul _ _))
  · intro h
    have hne : F ≠ 0 := by
      intro hz
      apply hf
      apply LinearMap.ext
      intro w
      obtain ⟨v, rfl⟩ := e.surjective w
      exact LinearMap.congr_fun hz v
    exact hasEigenvalue_of_commuting_complement K J' hk hc (Y.action.comp a) F hne hinter x z h


variable (hc : IsCompl I J)
  (hcompact : P.k.toSubmodule =
    (I.toSubmodule ⊓ P.k.toSubmodule) ⊔ (J.toSubmodule ⊓ P.k.toSubmodule))

include C hc hcompact in
private theorem exists_degreeZero_compactCartan_sum (H : D.h) :
    ∃ a b : D.h, ((a : P.k) : 𝔤) ∈ I ∧ ((b : P.k) : 𝔤) ∈ J ∧ a + b = H := by
  have hkm : ((H : P.k) : 𝔤) ∈ P.k.toSubmodule := (H : P.k).property
  rw [hcompact] at hkm
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp hkm
  let X : P.k := ⟨x, hx.2⟩
  let Y : P.k := ⟨y, hy.2⟩
  have hab (U V : D.h) : ⁅((U : P.k) : 𝔤), ((V : P.k) : 𝔤)⁆ = 0 := by
    rw [← C.include_eq U, ← C.include_eq V]
    exact congrArg Subtype.val (LieModule.IsTrivial.trivial (C.includeCompact U) (C.includeCompact V))
  have hX (Z : D.h) : ⁅x, ((Z : P.k) : 𝔤)⁆ = 0 := by
    have hsum : ⁅x, ((Z : P.k) : 𝔤)⁆ + ⁅y, ((Z : P.k) : 𝔤)⁆ = 0 := by
      exact (add_lie x y ((Z : P.k) : 𝔤)).symm.trans
        ((congrArg (fun t : 𝔤 ↦ ⁅t, ((Z : P.k) : 𝔤)⁆) hxy).trans (hab H Z))
    have hxI := lie_mem_left ℂ 𝔤 I x ((Z : P.k) : 𝔤) hx.1
    have hyJ := lie_mem_left ℂ 𝔤 J y ((Z : P.k) : 𝔤) hy.1
    have he : ⁅x, ((Z : P.k) : 𝔤)⁆ = -⁅y, ((Z : P.k) : 𝔤)⁆ := eq_neg_of_add_eq_zero_left hsum
    have hxJ : ⁅x, ((Z : P.k) : 𝔤)⁆ ∈ J := he.symm ▸ J.neg_mem hyJ
    exact (LieSubmodule.mem_bot _).mp (hc.disjoint.eq_bot ▸
      (show ⁅x, ((Z : P.k) : 𝔤)⁆ ∈ I ⊓ J from ⟨hxI, hxJ⟩))
  have hX' : X ∈ D.h := by
    rw [← LieSubalgebra.IsCartanSubalgebra.self_normalizing (H := D.h)]
    exact (D.h.mem_normalizer_iff X).mpr (fun v hv ↦
      (show ⁅X, v⁆ = 0 from Subtype.ext (hX ⟨v, hv⟩)).symm ▸ D.h.zero_mem)
  have he : X + Y = (H : P.k) := Subtype.ext hxy
  have hY' : Y ∈ D.h := by
    have hsub := D.h.sub_mem H.property hX'
    rwa [← he, add_sub_cancel_left] at hsub
  exact ⟨⟨X, hX'⟩, ⟨Y, hY'⟩, hx.1, hy.1, Subtype.ext he⟩

include C hIJ in
private theorem compactRoot_vanishes_on_one_ideal (α : D.h.root) :
    (∀ H : D.h, ((H : P.k) : 𝔤) ∈ I → α.1 H = 0) ∨
    (∀ H : D.h, ((H : P.k) : 𝔤) ∈ J → α.1 H = 0) := by
  obtain ⟨v, hv, hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show (rootSpace D.h (α.1 : D.h → ℂ)).toSubmodule ≠ ⊥ from
      fun h ↦ α.1.genWeightSpace_ne_bot' (LieSubmodule.toSubmodule_injective h))
  have hv₁ : (v : 𝔤) ≠ 0 := fun h ↦ hv₀ (Subtype.ext h)
  have hroot (H : D.h) : ⁅((H : P.k) : 𝔤), (v : 𝔤)⁆ = α.1 H • (v : 𝔤) :=
    congrArg Subtype.val (C.compactRootSpace_lie_eq_smul α.1.toLinear hv H)
  by_cases hI : (v : 𝔤) ∈ I
  · right
    intro H hH
    have hzero : ⁅((H : P.k) : 𝔤), (v : 𝔤)⁆ = 0 := by
      exact (lie_skew ((H : P.k) : 𝔤) (v : 𝔤)).symm.trans
        ((congrArg Neg.neg (hIJ v hI _ hH)).trans neg_zero)
    exact (smul_eq_zero.mp ((hroot H).symm.trans hzero)).resolve_right hv₁
  · left
    intro H hH
    by_contra hne
    apply hI
    have hmem : α.1 H • (v : 𝔤) ∈ I :=
      hroot H ▸ lie_mem_left ℂ 𝔤 I _ _ hH
    change (v : 𝔤) ∈ I.toSubmodule
    simpa only [smul_smul, inv_mul_cancel₀ hne, one_smul] using I.smul_mem (α.1 H)⁻¹ hmem

include hdeg hlevi hIJ hc hcompact in
/-- Highest weights of compact types in the same normalized irreducible
Levi module agree on the part of the compact Cartan in the radical ideal. -/
theorem degreeZero_highestWeight_eq_on_radicalIdeal
    (hZ : Z.IsIrreducible) (δ κ : CompactType A₀) (μ γ : C.Weight)
    (hμ : D.IsHighestWeight δ μ) (hγ : D.IsHighestWeight κ γ)
    (f : letI := corestrictRationalComodule (ρ) δ.action
      letI := (L).coaction
      Hom ℂ B (Fin δ.dim → ℂ) (L).V)
    (g : letI := corestrictRationalComodule (ρ) κ.action
      letI := (L).coaction
      Hom ℂ B (Fin κ.dim → ℂ) (L).V)
    (hf : letI := corestrictRationalComodule (ρ) δ.action
      letI := (L).coaction
      f.toLinearMap ≠ 0)
    (hg : letI := corestrictRationalComodule (ρ) κ.action
      letI := (L).coaction
      g.toLinearMap ≠ 0)
    (H : D.h) (hH : ((H : P.k) : 𝔤) ∈ I) :
    γ H = μ H := by
  classical
  obtain ⟨v, hv, hvH, hvP⟩ := P.compactTypePairLift_highest C.ambientPoints D δ μ hμ
  obtain ⟨w, hw, hwH, hwP⟩ := P.compactTypePairLift_highest C.ambientPoints D κ γ hγ
  have hreal (Y : D.h) (hY : ((Y : P.k) : 𝔤) ∈ I)
      (hneg : ∀ α : D.h.root, (α.1 D.positiveElement).re < 0 → (α.1 Y).re ≤ 0) :
      (γ Y).re = (μ Y).re := by
    have hm := C.compactType_weightEvaluation_of_highestWeight (P.compactTypePairLift C.ambientPoints δ)
      (P.compactTypePairLift_irreducible C.ambientPoints δ) Y hneg μ v hv hvH hvP
    have hn := C.compactType_weightEvaluation_of_highestWeight (P.compactTypePairLift C.ambientPoints κ)
      (P.compactTypePairLift_irreducible C.ambientPoints κ) Y hneg γ w hw hwH hwP
    have h₁ := C.hasEigenvalue_degreeZero_type_iff hdeg Z hlevi hIJ hZ δ f hf (Y : P.k) hY
    have h₂ := C.hasEigenvalue_degreeZero_type_iff hdeg Z hlevi hIJ hZ κ g hg (Y : P.k) hY
    exact le_antisymm
      (le_of_not_gt (fun h ↦ ((h₁ _).mpr ((h₂ _).mp hn.2.1)) (hm.2.2 _ h)))
      (le_of_not_gt (fun h ↦ ((h₂ _).mpr ((h₁ _).mp hm.2.1)) (hn.2.2 _ h)))
  obtain ⟨a, b, ha, hb, hab⟩ := C.exists_degreeZero_compactCartan_sum hc hcompact D.positiveElement
  have hrs (α : D.h.root) :
      (∀ Y : D.h, ((Y : P.k) : 𝔤) ∈ I → α.1 Y = 0) ∨ α.1 a = α.1 D.positiveElement := by
    rcases C.compactRoot_vanishes_on_one_ideal hIJ α with he | he
    · exact Or.inl he
    · right
      have ht := congrArg (α.1.toLinear : C.Weight) hab
      simpa only [map_add, LieModule.Weight.toLinear_apply, he b hb, add_zero] using ht
  have hpert (Y : D.h) (hY : ((Y : P.k) : 𝔤) ∈ I) :
      (γ Y).re = (μ Y).re := by
    let c : ℝ := ∑ α : D.h.root,
      |(α.1 Y).re / (α.1 D.positiveElement).re|
    have hneg (α : D.h.root) (hα : (α.1 D.positiveElement).re < 0) :
        (α.1 ((c : ℂ) • a + Y)).re ≤ 0 := by
      change ((α.1.toLinear : C.Weight) ((c : ℂ) • a + Y)).re ≤ 0
      rw [map_add, map_smul, smul_eq_mul, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rcases hrs α with he | he
      · change c * (α.1 a).re + (α.1 Y).re ≤ 0
        simp only [he a ha, he Y hY, Complex.zero_re, mul_zero, add_zero, le_refl]
      · change c * (α.1 a).re + (α.1 Y).re ≤ 0
        rw [he]
        have hbound : (α.1 Y).re ≤ c * (-(α.1 D.positiveElement).re) := by
          have hc₀ : 0 < -(α.1 D.positiveElement).re := neg_pos.mpr hα
          apply (div_le_iff₀ hc₀).mp
          calc
            _ ≤ |(α.1 Y).re / (-(α.1 D.positiveElement).re)| := le_abs_self _
            _ = |(α.1 Y).re / (α.1 D.positiveElement).re| := by rw [div_neg, abs_neg]
            _ ≤ c := Finset.single_le_sum
              (f := fun β : D.h.root ↦ |(β.1 Y).re / (β.1 D.positiveElement).re|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ α)
        rw [mul_neg] at hbound
        exact (add_le_add le_rfl hbound).trans_eq (add_neg_cancel _)
    have hna (α : D.h.root) (hα : (α.1 D.positiveElement).re < 0) : (α.1 a).re ≤ 0 := by
      rcases hrs α with he | he
      · simp only [he a ha, Complex.zero_re, le_refl]
      · exact (congrArg Complex.re he).trans_le hα.le
    have hy' : ((((c : ℂ) • a + Y : D.h) : P.k) : 𝔤) ∈ I :=
      I.add_mem (I.toSubmodule.smul_mem (c : ℂ) ha) hY
    have hh := hreal ((c : ℂ) • a + Y) hy' hneg
    have hha := hreal a ha hna
    simp only [map_add, map_smul, smul_eq_mul, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, hha] at hh
    exact add_left_cancel hh
  apply Complex.ext (hpert H hH)
  have him := hpert (Complex.I • H) (I.smul_mem Complex.I hH)
  simpa only [map_smul, smul_eq_mul, Complex.I_mul_re, neg_inj] using him

end ClassicalFPP.BottomLayerCartan
