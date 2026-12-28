import ClassicalFPP.CompactCorootBracket
import ClassicalFPP.StrictNilradicalRootSum
import ClassicalFPP.DegreeZeroSelectedComparison
import ClassicalFPP.OppositeInducedRadicalCohomology
import ClassicalFPP.CartanCompactKillingForm
import ClassicalFPP.ComplexifiedFixedAlgebra

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "U" => Q.u.toSubmodule
local notation "V" => Q.oppositeRadical.toSubmodule

/-- Both nilradicals of a parabolic of compact degree zero are contained
in the noncompact Cartan summand. -/
theorem nilradicals_le_noncompact_of_degree_zero (hdeg : Q.degree = 0) :
    (U) ≤ P.p ∧ (V) ≤ P.p := by
  have hd : (Q.u ⊓ P.k : LieSubalgebra ℂ 𝔤).toSubmodule = ⊥ :=
    Submodule.finrank_eq_zero.mp hdeg
  have hK : (P.k.comap Q.u.incl).toSubmodule = ⊥ := by
    refine eq_bot_iff.mpr ?_
    intro x hx
    have h : (x : 𝔤) ∈ (Q.u ⊓ P.k : LieSubalgebra ℂ 𝔤).toSubmodule :=
      ⟨x.property, hx⟩
    rw [hd, Submodule.mem_bot] at h
    exact Subtype.ext h
  have htop : Q.noncompactRadicalSubspace = ⊤ := by
    simpa only [hK, bot_sup_eq] using Q.isCompl_radical_compact_noncompact.sup_eq_top
  have hU : (U) ≤ P.p := by
    intro x hx
    have hp : (⟨x, hx⟩ : Q.u) ∈ Q.noncompactRadicalSubspace := htop.symm ▸ Submodule.mem_top
    exact hp
  have hconj {x : 𝔤} (hx : x ∈ P.p) : complexificationConjugation g₀ x ∈ P.p := by
    change x ∈ P.pReal.baseChange ℂ at hx
    rw [Submodule.baseChange_eq_span] at hx
    refine Submodule.span_induction (p := fun x _ ↦ complexificationConjugation g₀ x ∈ P.p) ?_
      (by simp) ?_ ?_ hx
    · rintro _ ⟨y, hy, rfl⟩
      change complexificationConjugation g₀ ((1 : ℂ) ⊗ₜ[ℝ] y) ∈ P.p
      simp only [complexificationConjugation_tmul, map_one]
      change _ ∈ P.pReal.baseChange ℂ
      rw [Submodule.baseChange_eq_span]
      exact Submodule.subset_span ⟨y, hy, rfl⟩
    · intro x y _ _ hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    · intro c x _ hx
      rw [complexificationConjugation_smul]
      exact Submodule.smul_mem _ _ hx
  refine ⟨hU, fun x hx ↦ ?_⟩
  simpa only [complexificationConjugation_involutive] using
    hconj (hU (Q.conjugation_mem_radical hx))

theorem lie_mem_compact_of_noncompact {x y : 𝔤} (hx : x ∈ P.p) (hy : y ∈ P.p) :
    ⁅x, y⁆ ∈ P.k := by
  apply (SectionFour.complexified_fixed_iff P.theta P.isCartan.1 _).mpr
  rw [LieEquiv.map_lie, P.complexificationTheta_neg hx, P.complexificationTheta_neg hy,
    neg_lie, lie_neg, neg_neg]

private theorem degreeZero_radical_bracket_eq_zero (hdeg : Q.degree = 0) :
    (∀ (x y : Q.u), ⁅(x : 𝔤), (y : 𝔤)⁆ = 0) ∧
      (∀ (x y : Q.oppositeRadical), ⁅(x : 𝔤), (y : 𝔤)⁆ = 0) := by
  obtain ⟨hu, hv⟩ := Q.nilradicals_le_noncompact_of_degree_zero hdeg
  have hu₀ : (U) ⊓ P.k.toSubmodule = ⊥ := Submodule.finrank_eq_zero.mp hdeg
  have hv₀ : (V) ⊓ P.k.toSubmodule = ⊥ :=
    Submodule.finrank_eq_zero.mp (Q.finrank_compact_oppositeRadical.trans hdeg)
  constructor
  · intro x y
    apply (Submodule.mem_bot ℂ).mp
    exact hu₀ ▸ (show ⁅(x : 𝔤), (y : 𝔤)⁆ ∈ (U) ⊓ P.k.toSubmodule from
      ⟨Q.u.lie_mem x.property y.property, ProperThetaStableParabolic.lie_mem_compact_of_noncompact (hu x.property) (hu y.property)⟩)
  · intro x y
    apply (Submodule.mem_bot ℂ).mp
    exact hv₀ ▸ (show ⁅(x : 𝔤), (y : 𝔤)⁆ ∈ (V) ⊓ P.k.toSubmodule from
      ⟨Q.oppositeRadical.lie_mem x.property y.property,
        ProperThetaStableParabolic.lie_mem_compact_of_noncompact (hv x.property) (hv y.property)⟩)

private theorem exists_radical_opposite_levi_sum (x : 𝔤) :
    ∃ (a : Q.u) (b : Q.oppositeRadical) (c : Q.l), x = (a : 𝔤) + ((b : 𝔤) + (c : 𝔤)) := by
  have h : x ∈ (U) ⊔ Q.oppositeParabolic.toSubmodule :=
    Q.isCompl_radical_oppositeParabolic.sup_eq_top.symm ▸ Submodule.mem_top
  obtain ⟨a, ha, y, hy, rfl⟩ := Submodule.mem_sup.mp h
  obtain ⟨c, b, hbc⟩ := Q.exists_opposite_split ⟨y, hy⟩
  exact ⟨⟨a, ha⟩, b, c, congrArg (a + ·) (hbc.trans (add_comm _ _))⟩

private theorem compact_le_levi_of_zero_degree (hdeg : Q.degree = 0) :
    P.k.toSubmodule ≤ Q.l.toSubmodule := by
  have hd : Module.finrank ℂ (P.k.toSubmodule ⧸ Q.compactLeviSubspace) = 0 := by
    rw [Q.finrank_compactLeviQuotient, hdeg, mul_zero]
  have ht : Q.compactLeviSubspace = ⊤ := Submodule.eq_top_of_finrank_eq (by
    simpa only [hd, zero_add] using Q.compactLeviSubspace.finrank_quotient_add_finrank)
  intro x hx
  have hm : (⟨x, hx⟩ : P.k.toSubmodule) ∈ Q.compactLeviSubspace :=
    ht.symm ▸ Submodule.mem_top
  exact hm

/-- The ideal generated by the positive and negative nilradicals has
compact Levi part in degree zero. Its complementary ideal lies in the
original Levi and centralizes both nilradicals. -/
theorem exists_degreeZero_radicalIdeal_decomposition
    (hC : AlgebraicPointsSeparate A) (hdeg : Q.degree = 0) :
    ∃ I J : LieIdeal ℂ 𝔤,
      IsCompl I J ∧ (U) ≤ I.toSubmodule ∧ (V) ≤ I.toSubmodule ∧
      I.toSubmodule ⊓ Q.l.toSubmodule ≤ P.k.toSubmodule ∧
      J.toSubmodule ≤ Q.l.toSubmodule ∧ ∀ x ∈ I, ∀ y ∈ J, ⁅x, y⁆ = 0 := by
  let R : Set 𝔤 := {z | ∃ (a : Q.u) (b : Q.oppositeRadical), z = ⁅(a : 𝔤), (b : 𝔤)⁆}
  let H := Submodule.span ℂ R
  let M := ((U) ⊔ (V)) ⊔ H
  obtain ⟨hup, hvp⟩ := Q.nilradicals_le_noncompact_of_degree_zero hdeg
  obtain ⟨huu, hvv⟩ := Q.degreeZero_radical_bracket_eq_zero hdeg
  have hH : H ≤ P.k.toSubmodule := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, b, rfl⟩
    exact ProperThetaStableParabolic.lie_mem_compact_of_noncompact (hup a.property) (hvp b.property)
  have hHl : H ≤ Q.l.toSubmodule := hH.trans (Q.compact_le_levi_of_zero_degree hdeg)
  have hUM : (U) ≤ M := le_sup_left.trans le_sup_left
  have hVM : (V) ≤ M := le_sup_right.trans le_sup_left
  have hHM : H ≤ M := le_sup_right
  have hab (a : Q.u) (b : Q.oppositeRadical) : ⁅(a : 𝔤), (b : 𝔤)⁆ ∈ H :=
    Submodule.subset_span ⟨a, b, rfl⟩
  have hlu (c : Q.l) (a : Q.u) : ⁅(c : 𝔤), (a : 𝔤)⁆ ∈ Q.u :=
    (Q.radical_lie (LieSubalgebra.inclusion Q.levi_le_parabolic c) a) ▸
      (Q.radicalAction (LieSubalgebra.inclusion Q.levi_le_parabolic c) a).property
  have hlH (c : Q.l) (z : 𝔤) (hz : z ∈ H) : ⁅(c : 𝔤), z⁆ ∈ H := by
    refine Submodule.span_induction (p := fun z _ ↦ ⁅(c : 𝔤), z⁆ ∈ H) ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨a, b, rfl⟩
      rw [leibniz_lie]
      exact H.add_mem (hab ⟨_, hlu c a⟩ b) (hab a ⟨_, Q.lie_mem_oppositeRadical c b⟩)
    · change (ad ℂ 𝔤 (c : 𝔤)) 0 ∈ H
      rw [map_zero]
      exact H.zero_mem
    · intro x y _ _ hx hy
      change (ad ℂ 𝔤 (c : 𝔤)) (x + y) ∈ H
      rw [map_add]
      exact H.add_mem hx hy
    · intro d x _ hx
      change (ad ℂ 𝔤 (c : 𝔤)) (d • x) ∈ H
      rw [map_smul]
      exact H.smul_mem d hx
  let I : LieIdeal ℂ 𝔤 :=
    { toSubmodule := M
      lie_mem := by
        intro x y hy
        obtain ⟨a, b, c, rfl⟩ := Q.exists_radical_opposite_levi_sum x
        obtain ⟨y₀, hy₀, z, hz, rfl⟩ := Submodule.mem_sup.mp hy
        obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp hy₀
        let d : Q.l := ⟨z, hHl hz⟩
        have hbv : ⁅(b : 𝔤), v⁆ ∈ M := by
          rw [← lie_skew]
          exact M.neg_mem (hHM (hab ⟨v, hv⟩ b))
        have haz : ⁅(a : 𝔤), z⁆ ∈ M := by
          rw [← lie_skew]
          exact M.neg_mem (hUM (hlu d a))
        have hbz : ⁅(b : 𝔤), z⁆ ∈ M := by
          rw [← lie_skew]
          exact M.neg_mem (hVM (Q.lie_mem_oppositeRadical d b))
        have h₁ : ⁅(a : 𝔤) + ((b : 𝔤) + (c : 𝔤)), v⁆ ∈ M := by
          rw [add_lie, add_lie, huu a ⟨v, hv⟩, zero_add]
          exact M.add_mem hbv (hUM (hlu c ⟨v, hv⟩))
        have h₂ : ⁅(a : 𝔤) + ((b : 𝔤) + (c : 𝔤)), w⁆ ∈ M := by
          rw [add_lie, add_lie, hvv b ⟨w, hw⟩, zero_add]
          exact M.add_mem (hHM (hab a ⟨w, hw⟩)) (hVM (Q.lie_mem_oppositeRadical c ⟨w, hw⟩))
        have h₃ : ⁅(a : 𝔤) + ((b : 𝔤) + (c : 𝔤)), z⁆ ∈ M := by
          rw [add_lie, add_lie]
          exact M.add_mem haz (M.add_mem hbz (hHM (hlH c z hz)))
        rw [lie_add, lie_add]
        exact M.add_mem (M.add_mem h₁ h₂) h₃ }
  let J := I.killingCompl
  have hc : IsCompl I J := LieIdeal.isCompl_killingCompl I
  have hIJ : ∀ x ∈ I, ∀ y ∈ J, ⁅x, y⁆ = 0 := by
    intro x hx y hy
    have h : ⁅x, y⁆ ∈ I ⊓ J := ⟨lie_mem_left ℂ 𝔤 I x y hx, J.lie_mem hy⟩
    simpa only [hc.disjoint.eq_bot, LieSubmodule.mem_bot] using h
  refine ⟨I, J, hc, hUM, hVM, ?_, ?_, hIJ⟩
  · intro x hx
    obtain ⟨hp, hl⟩ := hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hp
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
    have hlz : z ∈ Q.l := hHl hz
    have hop : b + z ∈ Q.oppositeParabolic.toSubmodule :=
      Submodule.mem_sup.mpr ⟨z, hlz, b, hb, add_comm _ _⟩
    have ha' : a ∈ Q.oppositeParabolic.toSubmodule := by
      have hs := Q.oppositeParabolic.toSubmodule.sub_mem
        (show (a + b) + z ∈ Q.oppositeParabolic.toSubmodule from
          (show Q.l.toSubmodule ≤ Q.oppositeParabolic.toSubmodule from le_sup_left) hl) hop
      simpa only [add_assoc, add_sub_cancel_right] using hs
    have ha₀ : a = 0 := (Submodule.mem_bot ℂ).mp
      (Q.isCompl_radical_oppositeParabolic.disjoint.eq_bot ▸
        (show a ∈ (U) ⊓ Q.oppositeParabolic.toSubmodule from ⟨ha, ha'⟩))
    subst a
    simp only [zero_add] at hl ⊢
    have hb' : b ∈ Q.q.toSubmodule := by
      simpa only [add_sub_cancel_right] using Q.q.toSubmodule.sub_mem
        (Q.levi_le_parabolic hl) (Q.levi_le_parabolic hlz)
    have hb₀ : b = 0 := (Submodule.mem_bot ℂ).mp
      (Q.isCompl_parabolic_oppositeRadical.disjoint.eq_bot ▸
        (show b ∈ Q.q.toSubmodule ⊓ (V) from ⟨hb', hb⟩))
    simpa only [hb₀, zero_add] using hH hz
  · intro x hx
    apply Q.mem_levi_iff_grading_lie_eq_zero.mpr
    have hm : ⁅(Q.grading : 𝔤), x⁆ ∈ I.toSubmodule := by
      obtain ⟨a, b, c, rfl⟩ := Q.exists_radical_opposite_levi_sum x
      let E := ad ℂ 𝔤 (Q.grading : 𝔤)
      have he : E c.val = 0 := Q.mem_levi_iff_grading_lie_eq_zero.mp c.property
      change E (a.val + (b.val + c.val)) ∈ I.toSubmodule
      rw [map_add, map_add, he, add_zero]
      exact I.add_mem (I.lie_mem (hUM a.property)) (I.lie_mem (hVM b.property))
    have hd : I.toSubmodule ⊓ J.toSubmodule = ⊥ := by
      rw [← LieSubmodule.inf_toSubmodule, hc.disjoint.eq_bot, LieSubmodule.bot_toSubmodule]
    exact (Submodule.mem_bot ℂ).mp (hd ▸
      (show ⁅(Q.grading : 𝔤), x⁆ ∈ I.toSubmodule ⊓ J.toSubmodule from ⟨hm, J.lie_mem hx⟩))


/-- The Levi is the sum of the compact part of the radical ideal and
the complementary ideal. The grading has zero component in the
complementary ideal. -/
theorem exists_degreeZero_levi_idealSplitting
    (hC : AlgebraicPointsSeparate A) (hdeg : Q.degree = 0) :
    ∃ I J : LieIdeal ℂ 𝔤,
      IsCompl I J ∧ (U) ≤ I.toSubmodule ∧ (V) ≤ I.toSubmodule ∧
      Q.l.toSubmodule = (I.toSubmodule ⊓ P.k.toSubmodule) ⊔ J.toSubmodule ∧
      P.k.toSubmodule = (I.toSubmodule ⊓ P.k.toSubmodule) ⊔ (J.toSubmodule ⊓ P.k.toSubmodule) ∧
      (Q.grading : 𝔤) ∈ I ∧ ∀ x ∈ I, ∀ y ∈ J, ⁅x, y⁆ = 0 := by
  obtain ⟨I, J, hc, hU, hV, hIl, hJl, hIJ⟩ :=
    Q.exists_degreeZero_radicalIdeal_decomposition hC hdeg
  have htot : I.toSubmodule ⊔ J.toSubmodule = ⊤ := by
    rw [← LieSubmodule.sup_toSubmodule, hc.sup_eq_top, LieSubmodule.top_toSubmodule]
  have hmk (x : 𝔤) : ∃ a ∈ I, ∃ b ∈ J, a + b = x :=
    Submodule.mem_sup.mp (htot.symm ▸ Submodule.mem_top : x ∈ I.toSubmodule ⊔ J.toSubmodule)
  have hkl : P.k.toSubmodule ≤ Q.l.toSubmodule :=
    Q.compact_le_levi_of_zero_degree hdeg
  have hlevi : Q.l.toSubmodule = (I.toSubmodule ⊓ P.k.toSubmodule) ⊔ J.toSubmodule := by
    refine le_antisymm ?_ (sup_le (inf_le_right.trans hkl) hJl)
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hmk x
    have hal : a ∈ Q.l.toSubmodule := by
      simpa only [add_sub_cancel_right] using Q.l.toSubmodule.sub_mem hx (hJl hb)
    exact Submodule.mem_sup.mpr ⟨a, ⟨ha, hIl ⟨ha, hal⟩⟩, b, hb, rfl⟩
  have hcompact : P.k.toSubmodule =
      (I.toSubmodule ⊓ P.k.toSubmodule) ⊔ (J.toSubmodule ⊓ P.k.toSubmodule) := by
    refine le_antisymm ?_ (sup_le inf_le_right inf_le_right)
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (hlevi ▸ hkl hx)
    have hbk : b ∈ P.k.toSubmodule := by
      have hsub := P.k.toSubmodule.sub_mem hx ha.2
      convert hsub using 1 <;> abel
    exact Submodule.mem_sup.mpr ⟨a, ha, b, ⟨hb, hbk⟩, rfl⟩
  refine ⟨I, J, hc, hU, hV, hlevi, hcompact, ?_, hIJ⟩

  · obtain ⟨a, ha, b, hb, he⟩ := hmk (Q.grading : 𝔤)
    have hbz : b ∈ LieAlgebra.center ℂ 𝔤 := by
      change ∀ x : 𝔤, ⁅x, b⁆ = 0
      intro x
      obtain ⟨u, hu, v, hv, rfl⟩ := hmk x
      rw [add_lie, hIJ u hu b hb, zero_add]
      have hvG := Q.mem_levi_iff_grading_lie_eq_zero.mp (hJl hv)
      rw [← he, add_lie, hIJ a ha v hv, zero_add] at hvG
      rw [← lie_skew, hvG, neg_zero]
    have hb₀ : b = 0 := by
      rw [LieAlgebra.center_eq_bot, LieSubmodule.mem_bot] at hbz
      exact hbz
    have hga : a = (Q.grading : 𝔤) := by simpa only [hb₀, add_zero] using he
    exact hga ▸ ha


end ClassicalFPP.ProperThetaStableParabolic


namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B} {D : CompactWeightData P}
  (C : BottomLayerCartan D Q)

local notation "𝔤" => ℂ ⊗[ℝ] g₀

/-- In degree zero the compact projection of any positive nilradical
coroot belongs to every ideal containing the positive nilradical. -/
theorem degreeZero_projected_radicalCoroot_mem
    (hdeg : Q.degree = 0) (I : LieIdeal ℂ 𝔤) (hU : Q.u.toSubmodule ≤ I.toSubmodule)
    (α : Q.C.h.root) (hα : 0 < (α.1 Q.grading).re) :
    ((C.projectCompact (Q.C.rootSystem.coroot α) : P.k) : 𝔤) ∈ I := by
  let t := Q.C.rootSystem.coroot α
  obtain ⟨x, y, hxy⟩ := canonicalCoroot_bracket Q.C.h α
  have hx : (x : 𝔤) ∈ Q.u := by
    change (x : 𝔤) ∈ ⨆ β : Module.Dual ℂ Q.C.h, ⨆ (_ : 0 < (β Q.grading).re),
      rootSpace Q.C.h (β : Q.C.h → ℂ)
    exact LieSubmodule.mem_iSup_of_mem α.1.toLinear
      (LieSubmodule.mem_iSup_of_mem hα x.property)
  have hy : (y : 𝔤) ∈ Q.oppositeRadical := by
    change (y : 𝔤) ∈ ⨆ β : Module.Dual ℂ Q.C.h, ⨆ (_ : 0 < (β (-Q.grading)).re),
      rootSpace Q.C.h (β : Q.C.h → ℂ)
    have hβ : 0 < ((-α.1.toLinear) (-Q.grading)).re := by
      simpa only [LinearMap.neg_apply, map_neg, neg_neg] using! hα
    exact LieSubmodule.mem_iSup_of_mem (-α.1.toLinear)
      (LieSubmodule.mem_iSup_of_mem hβ y.property)
  change ⁅(x : 𝔤), (y : 𝔤)⁆ = (t : 𝔤) at hxy
  obtain ⟨hup, hvp⟩ := Q.nilradicals_le_noncompact_of_degree_zero hdeg
  have htk : (t : 𝔤) ∈ P.k :=
    hxy ▸ ProperThetaStableParabolic.lie_mem_compact_of_noncompact (hup hx) (hvp hy)
  have hθ : P.theta.toLinearMap.baseChange ℂ (t : 𝔤) = (t : 𝔤) :=
    P.complexificationTheta_fixed htk
  have ht : ((C.projectCompact t : P.k) : 𝔤) = (t : 𝔤) := by
    rw [C.project_eq, hθ, ← two_smul ℂ, smul_smul]
    norm_num
  rw [ht, ← hxy]
  exact lie_mem_left ℂ 𝔤 I _ _ (hU hx)

/-- A weight difference which vanishes on the compact Cartan in the
radical ideal is orthogonal to each restricted positive radical root. -/
theorem degreeZero_weightForm_radicalRoot_eq_zero
    (hdeg : Q.degree = 0) (I : LieIdeal ℂ 𝔤) (hU : Q.u.toSubmodule ≤ I.toSubmodule)
    (ν : C.Weight) (hν : C.IsRealWeight ν)
    (hzero : ∀ H : D.h, ((H : P.k) : 𝔤) ∈ I → ν H = 0)
    (α : Q.C.h.root) (hα : 0 < (α.1 Q.grading).re) :
    D.weightForm ν (C.root α) = 0 := by
  have hz : (ν.comp C.projectCompact) (Q.C.rootSystem.coroot α) = 0 :=
    hzero _ (C.degreeZero_projected_radicalCoroot_mem hdeg I hU α hα)
  rw [C.weightForm_root_eq_coroot ν hν α (by rw [hz]; rfl), hz, Complex.zero_re, mul_zero]

/-- Adding a nonempty sum of positive radical roots to a highest weight
of at least the prescribed cost strictly increases that cost, provided
the change of base weight vanishes on the compact Cartan in the radical
ideal. The roots may repeat. -/
theorem degreeZero_cost_lt_of_radicalWeightDisplacement
    (hdeg : Q.degree = 0) (I : LieIdeal ℂ 𝔤) (hU : Q.u.toSubmodule ≤ I.toSubmodule)
    (μ γ η lambdaA : C.Weight) (hlambda : C.IsLambdaA μ lambdaA)
    (hq : C.ContainsLambdaAParabolic lambdaA) (hcost : D.cost μ ≤ D.cost γ)
    (hγ : C.IsRealWeight (γ - μ))
    (hzero : ∀ H : D.h, ((H : P.k) : 𝔤) ∈ I → γ H = μ H)
    (L : List {α : Q.C.h.root // 0 < (α.1 Q.grading).re}) (hL : L ≠ [])
    (hη : η = γ + (L.map fun α ↦ C.root α.val).sum) :
    D.cost μ < D.cost η := by
  let β (α : {α : Q.C.h.root // 0 < (α.1 Q.grading).re}) := C.root α.val
  let w := (L.map β).sum
  have hdom (α : {α : Q.C.h.root // 0 < (α.1 Q.grading).re}) :
      0 ≤ D.weightForm (γ + 2 • D.rho) (β α) := by
    have hp := C.isPos_of_positive_grading lambdaA hlambda.2.1 hq α.val α.property
    have hz := C.degreeZero_weightForm_radicalRoot_eq_zero hdeg I hU (γ - μ) hγ
      (fun H hH ↦ sub_eq_zero.mpr (hzero H hH)) α.val α.property
    change D.weightForm (γ - μ) (β α) = 0 at hz
    have he : γ + 2 • D.rho = (μ + 2 • D.rho) + (γ - μ) := by abel
    rw [he, map_add, LinearMap.add_apply, hz, add_zero]
    exact hlambda.1.2 α.val (by trivial) hp
  have hpair : 0 ≤ D.weightForm (γ + 2 • D.rho) w := by
    change 0 ≤ D.weightForm (γ + 2 • D.rho) (L.map β).sum
    clear hL hη w
    induction L with
    | nil => simp only [List.map_nil, List.sum_nil, map_zero, le_refl]
    | cons a l ih =>
      rw [List.map_cons, List.sum_cons, map_add]
      exact add_nonneg (hdom a) ih
  have hβ (α : {α : Q.C.h.root // 0 < (α.1 Q.grading).re}) :
      0 < (β α C.compactGrading).re := by
    change 0 < (α.val.1 (C.includeCompact C.compactGrading)).re
    rw [C.grading_eq]
    exact α.property
  have hle (K : List {α : Q.C.h.root // 0 < (α.1 Q.grading).re}) :
      0 ≤ ((K.map β).sum C.compactGrading).re := by
    induction K with
    | nil => simp
    | cons a l ih =>
      simpa only [List.map_cons, List.sum_cons, LinearMap.add_apply, Complex.add_re] using
        add_nonneg (hβ a).le ih
  have hw₀ : w ≠ 0 := by
    intro hx
    cases L with
    | nil => exact hL rfl
    | cons a l =>
      have hp : 0 < (w C.compactGrading).re := by
        simpa only [w, List.map_cons, List.sum_cons, LinearMap.add_apply, Complex.add_re] using
          add_pos_of_pos_of_nonneg (hβ a) (hle l)
      simpa only [hx, LinearMap.zero_apply, Complex.zero_re, lt_self_iff_false] using hp
  rw [hη]
  change D.cost μ < D.cost (γ + w)
  refine lt_of_le_of_lt hcost ?_
  let t := γ + 2 • D.rho
  have ht : γ + w + 2 • D.rho = t + w := add_right_comm _ _ _
  change D.weightForm t t < D.weightForm (γ + w + 2 • D.rho) (γ + w + 2 • D.rho)
  rw [ht]
  change 0 ≤ D.weightForm t w at hpair
  simp only [map_add, LinearMap.add_apply, D.symmetric.eq w t]
  linarith [D.positive w hw₀]

end ClassicalFPP.BottomLayerCartan
