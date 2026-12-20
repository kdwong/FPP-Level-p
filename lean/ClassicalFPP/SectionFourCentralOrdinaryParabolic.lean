import ClassicalFPP.SectionFourCentralOriginalCartanGeometry
import Mathlib.LinearAlgebra.Projection

/-! The ordinary real-root parabolic determined by the actual central split element. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private theorem cartan_zero_eigenspace_le_nonnegative
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    [IsKilling ℂ L] (h : LieSubalgebra ℂ L) [h.IsCartanSubalgebra] (H : h) :
    (LieAlgebra.ad ℂ L (H : L)).eigenspace 0 ≤
      (nonnegativeRootSubalgebra h H).toSubmodule := by
  let E := LieAlgebra.ad ℂ L (H : L)
  let V (t : ℂ) := ⨆ a : {a : Module.Dual ℂ h // a H = t},
    (rootSpace h (a.1 : h → ℂ)).toSubmodule
  have hle (t : ℂ) : V t ≤ E.eigenspace t := by
    refine iSup_le fun a x hx ↦ Module.End.mem_eigenspace_iff.mpr ?_
    exact (IsKilling.lie_eq_smul_of_mem_rootSpace hx H).trans
      (congrArg (fun c : ℂ ↦ c • x) a.property)
  have htop : ⨆ t, V t = ⊤ := by
    apply top_unique
    have hs := congrArg LieSubmodule.toSubmodule
      (LieModule.iSup_genWeightSpace_eq_top' ℂ h L)
    simp only [LieSubmodule.iSup_toSubmodule, LieSubmodule.top_toSubmodule] at hs
    rw [← hs]
    refine iSup_le fun a ↦ ?_
    exact (le_iSup (fun b : {b : Module.Dual ℂ h // b H = a H} ↦
      (rootSpace h (b.1 : h → ℂ)).toSubmodule) ⟨a.toLinear, rfl⟩).trans
        (le_iSup V (a H))
  have heq := (congrFun
    ((E.eigenspaces_iSupIndep.le_iff_eq_of_iSup_eq_top htop).mp hle) 0).symm
  rw [heq]
  simp only [V, nonnegativeRootSubalgebra, LieSubmodule.iSup_toSubmodule]
  refine iSup_le fun a ↦ ?_
  exact le_iSup_of_le a.1 (le_iSup_of_le (by rw [a.property]; norm_num) le_rfl)

private theorem nonnegative_lie_positive_mem
    {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (h : LieSubalgebra ℂ L) [LieRing.IsNilpotent h] (H : h)
    {x y : L} (hx : x ∈ nonnegativeRootSubalgebra h H)
    (hy : y ∈ positiveRootSubalgebra h H) :
    ⁅x, y⁆ ∈ positiveRootSubalgebra h H := by
  change x ∈ ⨆ a : Module.Dual ℂ h, ⨆ (_ : 0 ≤ (a H).re),
    rootSpace h (a : h → ℂ) at hx
  change y ∈ ⨆ b : Module.Dual ℂ h, ⨆ (_ : 0 < (b H).re),
    rootSpace h (b : h → ℂ) at hy
  change ⁅x, y⁆ ∈ ⨆ c : Module.Dual ℂ h, ⨆ (_ : 0 < (c H).re),
    rootSpace h (c : h → ℂ)
  induction hx using LieSubmodule.iSup_induction' with
  | zero => simp
  | add _ _ _ _ hu hv => rw [add_lie]; exact add_mem hu hv
  | mem a x hx =>
    by_cases ha : 0 ≤ (a H).re
    · have hxr : x ∈ rootSpace h (a : h → ℂ) := by simpa [ha] using hx
      induction hy using LieSubmodule.iSup_induction' with
      | zero => simp
      | add _ _ _ _ hu hv => rw [lie_add]; exact add_mem hu hv
      | mem b y hy =>
        by_cases hb : 0 < (b H).re
        · have hyr : y ∈ rootSpace h (b : h → ℂ) := by simpa [hb] using hy
          have hab : 0 < ((a + b) H).re := by
            simpa only [LinearMap.add_apply, Complex.add_re] using add_pos_of_nonneg_of_pos ha hb
          apply LieSubmodule.mem_iSup_of_mem (a + b)
          apply LieSubmodule.mem_iSup_of_mem hab
          exact LieAlgebra.lie_mem_genWeightSpace_of_mem_genWeightSpace hxr hyr
        · have hy0 : y = 0 := by simpa [hb] using hy
          simp [hy0]
    · have hx0 : x = 0 := by simpa [ha] using hx
      simp [hx0]

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
    (hpos : 0 < s) (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification
private local instance :
    (centralOriginalCartanGeometry s hs hpos μ hμ hlen hform).cartan.IsCartanSubalgebra :=
  (centralOriginalCartanGeometry s hs hpos μ hμ hlen hform).isCartan

/-- The positive real-root parabolic of the central symplectic datum.
The split element and Cartan are those of the proved original geometry. -/
def centralOriginalOrdinaryParabolic :
    LieSubalgebra ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  let G := centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
  nonnegativeRootSubalgebra G.cartan G.splitGrading

/-- Every nonnegative root space belongs to this actual root parabolic. -/
theorem centralOriginalOrdinaryParabolic_root_le
    (beta : (centralOriginalCartanGeometry s hs hpos μ hμ hlen hform).cartan.root)
    (hbeta : 0 ≤ (beta.1 (centralOriginalCartanGeometry s hs hpos μ hμ hlen hform).splitGrading).re) :
    (rootSpace (centralOriginalCartanGeometry s hs hpos μ hμ hlen hform).cartan
      (beta.1 : (centralOriginalCartanGeometry s hs hpos μ hμ hlen hform).cartan → ℂ)).toSubmodule ≤
      (centralOriginalOrdinaryParabolic s hs hpos μ hμ hlen hform).toSubmodule := by
  dsimp only [centralOriginalOrdinaryParabolic]
  simp only [nonnegativeRootSubalgebra, LieSubmodule.iSup_toSubmodule]
  exact le_iSup_of_le beta.1.toLinear (le_iSup_of_le hbeta le_rfl)

/-- The positive root nilradical belongs to the ordinary parabolic. -/
theorem centralOriginalOrdinaryRadical_le_parabolic :
    positiveRootSubalgebra
      (centralOriginalCartanGeometry s hs hpos μ hμ hlen hform).cartan
      (centralOriginalCartanGeometry s hs hpos μ hμ hlen hform).splitGrading ≤
      centralOriginalOrdinaryParabolic s hs hpos μ hμ hlen hform := by
  let G := centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
  change (positiveRootSubalgebra G.cartan G.splitGrading).toSubmodule ≤
    (nonnegativeRootSubalgebra G.cartan G.splitGrading).toSubmodule
  simp only [positiveRootSubalgebra, nonnegativeRootSubalgebra,
    LieSubmodule.iSup_toSubmodule]
  refine iSup_le fun beta ↦ iSup_le fun hbeta ↦ ?_
  exact le_iSup_of_le beta (le_iSup_of_le (le_of_lt hbeta) le_rfl)

/-- A nonzero root space belongs to the ordinary parabolic exactly when
its value on the chosen real split element is nonnegative. -/
theorem centralOriginalOrdinaryParabolic_root_le_iff
    (beta : (centralOriginalCartanGeometry s hs hpos μ hμ hlen hform).cartan.root) :
    (rootSpace (centralOriginalCartanGeometry s hs hpos μ hμ hlen hform).cartan
      (beta.1 : (centralOriginalCartanGeometry s hs hpos μ hμ hlen hform).cartan → ℂ)).toSubmodule ≤
      (centralOriginalOrdinaryParabolic s hs hpos μ hμ hlen hform).toSubmodule ↔
      0 ≤ (beta.1 (centralOriginalCartanGeometry s hs hpos μ hμ hlen hform).splitGrading).re := by
  let G := centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
  change (rootSpace G.cartan (beta.1 : G.cartan → ℂ)).toSubmodule ≤
      (nonnegativeRootSubalgebra G.cartan G.splitGrading).toSubmodule ↔
    0 ≤ (beta.1 G.splitGrading).re
  constructor
  · intro hle
    by_contra hn
    have hneg : 0 < (beta.1 (-G.splitGrading)).re := by
      simpa only [map_neg, Complex.neg_re] using neg_pos.mpr (lt_of_not_ge hn)
    have hp : (rootSpace G.cartan (beta.1 : G.cartan → ℂ)).toSubmodule ≤
        (positiveRootSubalgebra G.cartan (-G.splitGrading)).toSubmodule := by
      simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
      exact le_iSup_of_le beta.1.toLinear (le_iSup_of_le hneg le_rfl)
    have hd : Disjoint (nonnegativeRootSubalgebra G.cartan G.splitGrading).toSubmodule
        (positiveRootSubalgebra G.cartan (-G.splitGrading)).toSubmodule := by
      simpa only [neg_neg] using
        (isCompl_positive_nonpositive_rootSubalgebra G.cartan (-G.splitGrading)).symm.disjoint
    have hz : (rootSpace G.cartan (beta.1 : G.cartan → ℂ)).toSubmodule = ⊥ :=
      disjoint_self.mp (hd.mono hle hp)
    obtain ⟨x, hx, hxne⟩ := beta.1.exists_ne_zero
    have hx' : x ∈ (rootSpace G.cartan (beta.1 : G.cartan → ℂ)).toSubmodule := hx
    rw [hz, Submodule.mem_bot] at hx'
    exact hxne hx'
  · exact centralOriginalOrdinaryParabolic_root_le s hs hpos μ hμ hlen hform beta

/-- The common Cartan lies in the ordinary root parabolic. -/
theorem centralOriginalOrdinaryParabolic_cartan_le :
    (centralOriginalCartanGeometry s hs hpos μ hμ hlen hform).cartan ≤
      centralOriginalOrdinaryParabolic s hs hpos μ hμ hlen hform := by
  let G := centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
  change G.cartan.toSubmodule ≤
    (nonnegativeRootSubalgebra G.cartan G.splitGrading).toSubmodule
  have hz : (rootSpace G.cartan (0 : G.cartan → ℂ)).toSubmodule =
      G.cartan.toSubmodule := by
    rw [rootSpace_zero_eq]
    rfl
  rw [← hz]
  simp only [nonnegativeRootSubalgebra, LieSubmodule.iSup_toSubmodule]
  exact le_iSup_of_le (0 : Module.Dual ℂ G.cartan)
    (le_iSup_of_le (by simp) le_rfl)

/-- The actual centralizer of the chosen real split element is contained
in its nonnegative root parabolic. -/
theorem centralOriginalOrdinaryLevi_le_parabolic :
    (centralOriginalCartanGeometry s hs hpos μ hμ hlen hform).levi ≤
      centralOriginalOrdinaryParabolic s hs hpos μ hμ hlen hform := by
  let G := centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
  change (LieAlgebra.ad ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ)
      (G.splitGrading : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ)).ker ≤
    (nonnegativeRootSubalgebra G.cartan G.splitGrading).toSubmodule
  rw [← Module.End.eigenspace_zero]
  exact cartan_zero_eigenspace_le_nonnegative G.cartan G.splitGrading

/-- A root vanishing on the real split element belongs to its actual
centralizer. The vanishing of the imaginary part follows from the proved
reality of the roots of this common Cartan. -/
theorem centralOriginalOrdinaryZeroRoot_le_levi
    (beta : (centralOriginalCartanGeometry s hs hpos μ hμ hlen hform).cartan.root)
    (hzero :
      (beta.1 (centralOriginalCartanGeometry s hs hpos μ hμ hlen hform).splitGrading).re = 0) :
    (rootSpace (centralOriginalCartanGeometry s hs hpos μ hμ hlen hform).cartan
      (beta.1 : (centralOriginalCartanGeometry s hs hpos μ hμ hlen hform).cartan → ℂ)).toSubmodule ≤
      (centralOriginalCartanGeometry s hs hpos μ hμ hlen hform).levi.toSubmodule := by
  let G := centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
  have him : (beta.1 G.splitGrading).im = 0 :=
    G.ordinary_roots_real beta G.splitGrading rfl
  have heval : beta.1 G.splitGrading = 0 := Complex.ext hzero him
  intro x hx
  change ⁅(G.splitGrading : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ), x⁆ = 0
  change x ∈ (rootSpace G.cartan (beta.1 : G.cartan → ℂ)).toSubmodule at hx
  have he := IsKilling.lie_eq_smul_of_mem_rootSpace hx G.splitGrading
  rw [G.cartan.coe_bracket_of_module] at he
  simpa only [heval, zero_smul] using he

/-- The ordinary parabolic is the sum of the actual split centralizer and
the positive root nilradical. The equality is for the original symplectic
Lie algebra and its prescribed real split element. -/
theorem centralOriginalOrdinaryParabolic_eq_levi_sup_radical :
    (centralOriginalOrdinaryParabolic s hs hpos μ hμ hlen hform).toSubmodule =
      (centralOriginalCartanGeometry s hs hpos μ hμ hlen hform).levi.toSubmodule ⊔
        (positiveRootSubalgebra
          (centralOriginalCartanGeometry s hs hpos μ hμ hlen hform).cartan
          (centralOriginalCartanGeometry s hs hpos μ hμ hlen hform).splitGrading).toSubmodule := by
  let G := centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
  change (nonnegativeRootSubalgebra G.cartan G.splitGrading).toSubmodule =
    G.levi.toSubmodule ⊔ (positiveRootSubalgebra G.cartan G.splitGrading).toSubmodule
  apply le_antisymm
  · simp only [nonnegativeRootSubalgebra, LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun beta ↦ iSup_le fun hbeta ↦ ?_
    by_cases hzero : (beta G.splitGrading).re = 0
    · by_cases hz : beta = 0
      · subst beta
        change (rootSpace G.cartan (0 : G.cartan → ℂ)).toSubmodule ≤ _
        rw [rootSpace_zero_eq]
        exact le_sup_of_le_left (show G.cartan.toSubmodule ≤ G.levi.toSubmodule from
          G.cartan_le_ordinaryLevi)
      · by_cases hR : rootSpace G.cartan (beta : G.cartan → ℂ) = ⊥
        · simp only [hR, LieSubmodule.bot_toSubmodule, bot_le]
        · let w : Weight ℂ G.cartan (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
            ⟨beta, hR⟩
          have hw : w.IsNonZero := fun h ↦ hz (DFunLike.coe_injective h)
          let α : G.cartan.root := ⟨w, by simpa [LieSubalgebra.root] using hw⟩
          exact le_sup_of_le_left
            (centralOriginalOrdinaryZeroRoot_le_levi s hs hpos μ hμ hlen hform α hzero)
    · have hpos : 0 < (beta G.splitGrading).re := lt_of_le_of_ne hbeta (Ne.symm hzero)
      have hp : (rootSpace G.cartan (beta : G.cartan → ℂ)).toSubmodule ≤
          (positiveRootSubalgebra G.cartan G.splitGrading).toSubmodule := by
        simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
        exact le_iSup_of_le beta (le_iSup_of_le hpos le_rfl)
      exact le_sup_of_le_right hp
  · exact sup_le
      (centralOriginalOrdinaryLevi_le_parabolic s hs hpos μ hμ hlen hform)
      (centralOriginalOrdinaryRadical_le_parabolic s hs hpos μ hμ hlen hform)

/-- The split centralizer and positive root nilradical meet trivially. -/
theorem centralOriginalOrdinaryLevi_disjoint_radical :
    Disjoint
      (centralOriginalCartanGeometry s hs hpos μ hμ hlen hform).levi.toSubmodule
      (positiveRootSubalgebra
        (centralOriginalCartanGeometry s hs hpos μ hμ hlen hform).cartan
        (centralOriginalCartanGeometry s hs hpos μ hμ hlen hform).splitGrading).toSubmodule := by
  let G := centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
  have hlevi : G.levi.toSubmodule ≤
      (nonnegativeRootSubalgebra G.cartan (-G.splitGrading)).toSubmodule := by
    intro x hx
    have hx0 : ⁅(G.splitGrading : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ), x⁆ = 0 := hx
    have hxneg : x ∈
        (LieAlgebra.ad ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ)
          ((-G.splitGrading : G.cartan) : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ)).eigenspace 0 := by
      apply Module.End.mem_eigenspace_iff.mpr
      change ⁅((-G.splitGrading : G.cartan) :
        ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ), x⁆ = (0 : ℂ) • x
      have hn : ((-G.splitGrading : G.cartan) :
          ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) =
          -(G.splitGrading : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := rfl
      rw [hn, neg_lie, hx0, neg_zero, zero_smul]
    exact cartan_zero_eigenspace_le_nonnegative G.cartan (-G.splitGrading) hxneg
  exact (isCompl_positive_nonpositive_rootSubalgebra G.cartan G.splitGrading).disjoint.symm.mono_left hlevi

/-- Inside the ordinary parabolic, its split centralizer and nilradical
are complementary complex subspaces. -/
theorem centralOriginalOrdinaryLevi_isCompl_radical :
    let G := centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
    let p := (centralOriginalOrdinaryParabolic s hs hpos μ hμ hlen hform).toSubmodule
    IsCompl (G.levi.toSubmodule.comap p.subtype)
      ((positiveRootSubalgebra G.cartan G.splitGrading).toSubmodule.comap p.subtype) := by
  dsimp only
  let G := centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
  let p := (centralOriginalOrdinaryParabolic s hs hpos μ hμ hlen hform).toSubmodule
  let l := G.levi.toSubmodule
  let u := (positiveRootSubalgebra G.cartan G.splitGrading).toSubmodule
  have hl : l ≤ p := centralOriginalOrdinaryLevi_le_parabolic s hs hpos μ hμ hlen hform
  have hu : u ≤ p := centralOriginalOrdinaryRadical_le_parabolic s hs hpos μ hμ hlen hform
  have hd : Disjoint l u :=
    centralOriginalOrdinaryLevi_disjoint_radical s hs hpos μ hμ hlen hform
  have hsum : p = l ⊔ u :=
    centralOriginalOrdinaryParabolic_eq_levi_sup_radical s hs hpos μ hμ hlen hform
  apply IsCompl.mk
  · rw [disjoint_iff, ← Submodule.comap_inf, hd.eq_bot]
    simp
  · rw [codisjoint_iff, ← Submodule.comap_sup_of_injective]
    · rw [← hsum]
      change p.comap p.subtype = ⊤
      simp
    · exact Subtype.val_injective
    · simpa only [Submodule.range_subtype] using hl
    · simpa only [Submodule.range_subtype] using hu

/-- The linear Levi projection of the actual ordinary root parabolic.
Its kernel is the positive root nilradical. -/
def centralOriginalOrdinaryLeviProjection :
    (centralOriginalOrdinaryParabolic s hs hpos μ hμ hlen hform) →ₗ[ℂ]
      (centralOriginalCartanGeometry s hs hpos μ hμ hlen hform).levi := by
  let G := centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
  let p := (centralOriginalOrdinaryParabolic s hs hpos μ hμ hlen hform).toSubmodule
  let l := G.levi.toSubmodule.comap p.subtype
  let u := (positiveRootSubalgebra G.cartan G.splitGrading).toSubmodule.comap p.subtype
  have hc : IsCompl l u :=
    centralOriginalOrdinaryLevi_isCompl_radical s hs hpos μ hμ hlen hform
  let e : l →ₗ[ℂ] G.levi :=
    { toFun := fun x ↦ ⟨x.val.val, x.property⟩
      map_add' := by intro x y; apply Subtype.ext; rfl
      map_smul' := by intro a x; apply Subtype.ext; rfl }
  exact e.comp (l.projectionOnto u hc)

/-- The Levi projection restricts to the identity on the actual split
centralizer. -/
theorem centralOriginalOrdinaryLeviProjection_retraction
    (X : (centralOriginalCartanGeometry s hs hpos μ hμ hlen hform).levi) :
    centralOriginalOrdinaryLeviProjection s hs hpos μ hμ hlen hform
      (LieSubalgebra.inclusion
        (centralOriginalOrdinaryLevi_le_parabolic s hs hpos μ hμ hlen hform) X) = X := by
  let G := centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
  let p := (centralOriginalOrdinaryParabolic s hs hpos μ hμ hlen hform).toSubmodule
  let l := G.levi.toSubmodule.comap p.subtype
  let u := (positiveRootSubalgebra G.cartan G.splitGrading).toSubmodule.comap p.subtype
  have hc : IsCompl l u :=
    centralOriginalOrdinaryLevi_isCompl_radical s hs hpos μ hμ hlen hform
  have hx : (LieSubalgebra.inclusion
      (centralOriginalOrdinaryLevi_le_parabolic s hs hpos μ hμ hlen hform) X : p) ∈ l :=
    X.property
  unfold centralOriginalOrdinaryLeviProjection
  simp only [LinearMap.comp_apply]
  rw [Submodule.projectionOnto_apply_of_mem_left hc hx]
  rfl

/-- The kernel of the Levi projection is precisely the positive root
nilradical inside the actual ordinary parabolic. -/
theorem centralOriginalOrdinaryLeviProjection_kernel
    (X : centralOriginalOrdinaryParabolic s hs hpos μ hμ hlen hform) :
    centralOriginalOrdinaryLeviProjection s hs hpos μ hμ hlen hform X = 0 ↔
      X.val ∈ positiveRootSubalgebra
        (centralOriginalCartanGeometry s hs hpos μ hμ hlen hform).cartan
        (centralOriginalCartanGeometry s hs hpos μ hμ hlen hform).splitGrading := by
  let G := centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
  let p := (centralOriginalOrdinaryParabolic s hs hpos μ hμ hlen hform).toSubmodule
  let l := G.levi.toSubmodule.comap p.subtype
  let u := (positiveRootSubalgebra G.cartan G.splitGrading).toSubmodule.comap p.subtype
  have hc : IsCompl l u :=
    centralOriginalOrdinaryLevi_isCompl_radical s hs hpos μ hμ hlen hform
  let e : l →ₗ[ℂ] G.levi :=
    { toFun := fun x ↦ ⟨x.val.val, x.property⟩
      map_add' := by intro x y; apply Subtype.ext; rfl
      map_smul' := by intro a x; apply Subtype.ext; rfl }
  have he : Function.Injective e := by
    intro x y h
    have hv : x.val.val = y.val.val :=
      congrArg (fun z : G.levi ↦ (z : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ)) h
    exact Subtype.ext (Subtype.ext hv)
  change e (l.projectionOnto u hc X) = 0 ↔ X ∈ u
  constructor
  · intro h
    have hz : l.projectionOnto u hc X = 0 := he (by simpa using h)
    exact (Submodule.projectionOnto_apply_eq_zero_iff hc).mp hz
  · intro h
    have hz := (Submodule.projectionOnto_apply_eq_zero_iff hc).mpr h
    rw [hz, map_zero]

/-- The positive root nilradical is an ideal of the actual ordinary
parabolic. -/
theorem centralOriginalOrdinaryRadical_lie_mem
    (X : centralOriginalOrdinaryParabolic s hs hpos μ hμ hlen hform)
    (Y : positiveRootSubalgebra
      (centralOriginalCartanGeometry s hs hpos μ hμ hlen hform).cartan
      (centralOriginalCartanGeometry s hs hpos μ hμ hlen hform).splitGrading) :
    ⁅X.val, Y.val⁆ ∈ positiveRootSubalgebra
      (centralOriginalCartanGeometry s hs hpos μ hμ hlen hform).cartan
      (centralOriginalCartanGeometry s hs hpos μ hμ hlen hform).splitGrading := by
  let G := centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
  exact nonnegative_lie_positive_mem G.cartan G.splitGrading X.property Y.property

/-- The Levi projection preserves the Lie bracket. -/
theorem centralOriginalOrdinaryLeviProjection_lie
    (X Y : centralOriginalOrdinaryParabolic s hs hpos μ hμ hlen hform) :
    centralOriginalOrdinaryLeviProjection s hs hpos μ hμ hlen hform ⁅X, Y⁆ =
      ⁅centralOriginalOrdinaryLeviProjection s hs hpos μ hμ hlen hform X,
        centralOriginalOrdinaryLeviProjection s hs hpos μ hμ hlen hform Y⁆ := by
  let G := centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
  let P := centralOriginalOrdinaryParabolic s hs hpos μ hμ hlen hform
  let f : P →ₗ[ℂ] G.levi :=
    centralOriginalOrdinaryLeviProjection s hs hpos μ hμ hlen hform
  let j : G.levi →ₗ⁅ℂ⁆ P :=
    LieSubalgebra.inclusion
      (centralOriginalOrdinaryLevi_le_parabolic s hs hpos μ hμ hlen hform)
  have hj (Z : G.levi) : f (j Z) = Z :=
    centralOriginalOrdinaryLeviProjection_retraction s hs hpos μ hμ hlen hform Z
  have hideal (Z W : P) (hW : f W = 0) : f ⁅Z, W⁆ = 0 := by
    have hrad : W.val ∈ positiveRootSubalgebra G.cartan G.splitGrading :=
      (centralOriginalOrdinaryLeviProjection_kernel s hs hpos μ hμ hlen hform W).mp hW
    have hbr : (⁅Z, W⁆ : P).val ∈ positiveRootSubalgebra G.cartan G.splitGrading :=
      centralOriginalOrdinaryRadical_lie_mem s hs hpos μ hμ hlen hform Z ⟨W.val, hrad⟩
    exact (centralOriginalOrdinaryLeviProjection_kernel s hs hpos μ hμ hlen hform ⁅Z, W⁆).mpr hbr
  let A : P := X - j (f X)
  let B : P := Y - j (f Y)
  have hA : f A = 0 := by simp only [A, map_sub, hj, sub_self]
  have hB : f B = 0 := by simp only [B, map_sub, hj, sub_self]
  have hX : X = j (f X) + A := by dsimp [A]; abel
  have hY : Y = j (f Y) + B := by dsimp [B]; abel
  have hleft : f ⁅A, j (f Y)⁆ = 0 := by
    rw [← lie_skew, map_neg, hideal _ _ hA, neg_zero]
  calc
    f ⁅X, Y⁆ = f ⁅j (f X) + A, j (f Y) + B⁆ := by rw [← hX, ← hY]
    _ = f ⁅j (f X), j (f Y)⁆ := by
      simp only [add_lie, lie_add, map_add, hideal _ _ hB, hleft, add_zero]
    _ = ⁅f X, f Y⁆ := by rw [← LieHom.map_lie j, hj]

/-- The actual ordinary Lie parabolic retracts onto the centralizer of
the selected real split element. -/
def centralOriginalOrdinaryLeviLieProjection :
    (centralOriginalOrdinaryParabolic s hs hpos μ hμ hlen hform) →ₗ⁅ℂ⁆
      (centralOriginalCartanGeometry s hs hpos μ hμ hlen hform).levi where
  toLinearMap := centralOriginalOrdinaryLeviProjection s hs hpos μ hμ hlen hform
  map_lie' := by
    intro X Y
    exact centralOriginalOrdinaryLeviProjection_lie s hs hpos μ hμ hlen hform X Y

/-- The adjoint action of the actual ordinary parabolic on its positive
root nilradical. -/
def centralOriginalOrdinaryRadicalAction :
    (centralOriginalOrdinaryParabolic s hs hpos μ hμ hlen hform) →ₗ⁅ℂ⁆
      Module.End ℂ
        (positiveRootSubalgebra
          (centralOriginalCartanGeometry s hs hpos μ hμ hlen hform).cartan
          (centralOriginalCartanGeometry s hs hpos μ hμ hlen hform).splitGrading) where
  toFun X :=
    { toFun := fun v ↦ ⟨⁅X.val, v.val⁆,
        centralOriginalOrdinaryRadical_lie_mem s hs hpos μ hμ hlen hform X v⟩
      map_add' := by intro v w; apply Subtype.ext; exact lie_add X.val v.val w.val
      map_smul' := by intro z v; apply Subtype.ext; exact lie_smul z X.val v.val }
  map_add' X Y := by
    apply LinearMap.ext
    intro v
    exact Subtype.ext (add_lie X.val Y.val v.val)
  map_smul' z X := by
    apply LinearMap.ext
    intro v
    exact Subtype.ext (smul_lie z X.val v.val)
  map_lie' := by
    intro X Y
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change ⁅⁅X.val, Y.val⁆, v.val⁆ =
      ⁅X.val, ⁅Y.val, v.val⁆⁆ - ⁅Y.val, ⁅X.val, v.val⁆⁆
    rw [leibniz_lie, add_sub_cancel_right]

theorem centralOriginalOrdinaryRadicalAction_lie
    (X : centralOriginalOrdinaryParabolic s hs hpos μ hμ hlen hform)
    (v : positiveRootSubalgebra
      (centralOriginalCartanGeometry s hs hpos μ hμ hlen hform).cartan
      (centralOriginalCartanGeometry s hs hpos μ hμ hlen hform).splitGrading) :
    ((centralOriginalOrdinaryRadicalAction s hs hpos μ hμ hlen hform X v :
      positiveRootSubalgebra
        (centralOriginalCartanGeometry s hs hpos μ hμ hlen hform).cartan
        (centralOriginalCartanGeometry s hs hpos μ hμ hlen hform).splitGrading) :
      ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) = ⁅X.val, v.val⁆ := rfl

end ClassicalFPP.SectionFour
