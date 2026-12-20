import ClassicalFPP.SectionFourCentralCommonRootCount
import ClassicalFPP.SectionFourCentralHalfRootData
import ClassicalFPP.SectionFourCentralSplitCoordinates

/-! The selected nonimaginary half contains exactly two cross roots
per paired plane on every residual coordinate sign. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

private theorem halfChoice_card {R : Type*} [Fintype R]
    (theta : Equiv.Perm R) (htheta : Function.Involutive theta)
    (C : Finset R) (N : R → Prop) [DecidablePred N] (hN : ∀ x, N (theta x) ↔ N x)
    (hhalf : ∀ x, N x → (x ∈ C ↔ theta x ∉ C))
    (s : ℕ) (hcount : (Finset.univ.filter N).card = 4 * s) :
    (C.filter N).card = 2 * s := by
  let D := C.filter N
  have hpart : D ∪ D.image theta = Finset.univ.filter N := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hN y).mpr (Finset.mem_filter.mp hy).2⟩
    · intro hx
      have hn := (Finset.mem_filter.mp hx).2
      by_cases hc : x ∈ C
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hc, hn⟩)
      · have htc : theta x ∈ C := by
          by_contra ht
          exact hc ((hhalf x hn).mpr ht)
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨theta x, Finset.mem_filter.mpr ⟨htc, (hN x).mpr hn⟩, htheta x⟩)
  have hdis : Disjoint D (D.image theta) := by
    apply Finset.disjoint_left.mpr
    intro x hx hxi
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxi
    obtain ⟨hyC, hyN⟩ := Finset.mem_filter.mp hy
    exact ((hhalf y hyN).mp hyC) (Finset.mem_filter.mp hx).1
  have hc := Finset.card_union_of_disjoint hdis
  rw [hpart, Finset.card_image_of_injective _ theta.injective, hcount] at hc
  change D.card = 2 * s
  omega

private def residualSplitFunction {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) (ell : Fin n)
    (hell : s ≤ ell.val ∧ ell.val < n - s) : centralSplitFunctions s hs :=
  ⟨Pi.single ell 1, by
    have he : centralPairedAxes s hs ell = ell := by
      rw [centralPairedAxes_apply, if_neg (by omega)]
    intro i
    have hi : centralPairedAxes s hs i = ell ↔ i = ell := by
      constructor
      · intro hx
        exact (centralPairedAxes s hs).injective (hx.trans he.symm)
      · rintro rfl
        exact he
    simp only [Pi.single_apply, eq_comm (a := ell), hi]⟩

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ} (hpos : 0 < s)
    (mu : Fin n → ℤ) (hmu : Antitone mu) (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

local notation "G" => centralOriginalCartanGeometry s hs hpos mu hmu hlen hform
local notation "Q" => originalContentParabolic n mu hmu
  (central_signedContent_ne_zero s hpos mu hlen hform)
local notation "h" => centralCommonCartan s hs
local notation "z" => centralCommonCartanCoordinates s hs


variable {O T : Type} [CommRing O] [HopfAlgebra ℂ O]
    [CommRing T] [HopfAlgebra ℂ T]
    {I : OrdinaryInduction.SRV.InductionGeometry
      (centralOriginalCartanGeometry s hs hpos mu hmu hlen hform) O T}
    (K : OrdinaryInduction.SRV.HalfRootData I)
    (F : (centralCommonCartan s hs).root ≃
      {v : Fin n → ℤ // v ∈ integerSymplecticRootSet n})
    (hF : ∀ (beta : (centralCommonCartan s hs).root) (H : centralCommonCartan s hs),
      beta.1 H = integerCoordinateFunctional (centralCommonCartanCoordinates s hs) (F beta).val H)

include hF

/-- The involution negates the coefficient on every residual split axis. -/
theorem centralHalfRoot_theta_residual_coefficient
    (ell : Fin n) (hell : s ≤ ell.val ∧ ell.val < n - s) (beta : (h).root) :
    (F (K.thetaRoot beta)).val ell = -(F beta).val ell := by
  let d := residualSplitFunction s hs ell hell
  let H : (G).splitSpace := centralOriginalRealSplitElement s hs hpos mu hmu hlen hform d
  have hz (i : Fin n) : (z) H.val i = if i = ell then 1 else 0 := by
    rw [centralCommonCartanCoordinates_apply]
    change (centralCommonCoordinates s hs
      ((1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs d)).val (.inl i) (.inl i) = _
    rw [centralCommonCoordinates_realSplit]
    by_cases hi : i = ell
    · subst i
      simp [d, residualSplitFunction, Pi.single_apply]
    · simp [d, residualSplitFunction, Pi.single_apply, hi, Ne.symm hi]
  have he (alpha : (h).root) : alpha.1 H.val = ((F alpha).val ell : ℂ) := by
    rw [hF, integerCoordinateFunctional_apply]
    simp_rw [hz]
    simp
  have htheta : (G).thetaCartan H.val = -H.val := by
    have ht := Module.End.mem_eigenspace_iff.mp H.property
    change (G).thetaCartan H.val = (-1 : ℂ) • H.val at ht
    simpa only [neg_one_smul] using ht
  have hc : ((F (K.thetaRoot beta)).val ell : ℂ) = -((F beta).val ell : ℂ) := calc
    _ = (K.thetaRoot beta).1 H.val := (he (K.thetaRoot beta)).symm
    _ = beta.1 ((G).thetaCartan H.val) := K.thetaRoot_weight beta H.val
    _ = beta.1 (-H.val) := congrArg (fun X : (G).cartan ↦ beta.1 X) htheta
    _ = -beta.1 H.val := map_neg beta.1.toLinear H.val
    _ = -((F beta).val ell : ℂ) := congrArg Neg.neg (he beta)
  exact Int.cast_injective (α := ℂ) (by simpa only [Int.cast_neg] using hc)

/-- A root with odd residual coefficient is not fixed by theta. -/
theorem centralHalfRoot_residual_not_fixed
    (ell : Fin n) (hell : s ≤ ell.val ∧ ell.val < n - s) (beta : (h).root)
    (hb : |(F beta).val ell| = 1) : K.thetaRoot beta ≠ beta := by
  intro ht
  have he := centralHalfRoot_theta_residual_coefficient
    s hs hpos mu hmu hlen hform K F hF ell hell beta
  rw [ht] at he
  have hz : (F beta).val ell = 0 := by omega
  rw [hz] at hb
  norm_num at hb

/-- For every allowed half-root choice in the same actual geometry,
there are exactly 2s selected roots negative under a residual sign. -/
theorem centralHalfRoot_residual_selected_count
    (ell : Fin n) (hell : s ≤ ell.val ∧ ell.val < n - s) :
    (K.chosen.filter (fun beta ↦ |(F beta).val ell| = 1)).card = 2 * s := by
  let N := fun beta : (h).root ↦ |(F beta).val ell| = 1 ∧
    (rootSpace h (beta.1 : h → ℂ)).toSubmodule ≤ (Q).u.toSubmodule
  have htheta : K.thetaRoot = centralOriginalThetaRoot s hs hpos mu hmu hlen hform := by
    apply Equiv.ext
    intro beta
    apply (IsKilling.rootSystem h).root.injective
    ext H
    change (K.thetaRoot beta).1 H =
      (centralOriginalThetaRoot s hs hpos mu hmu hlen hform beta).1 H
    rw [K.thetaRoot_weight, centralOriginalThetaRoot_weight]
  have hr (beta : (h).root) :
      (rootSpace h (beta.1 : h → ℂ)).toSubmodule ≤ (Q).u.toSubmodule ↔
      (rootSpace h ((K.thetaRoot beta).1 : h → ℂ)).toSubmodule ≤ (Q).u.toSubmodule := by
    rw [htheta]
    exact centralOriginalRadicalRoot_theta_invariant s hs hpos mu hmu hlen hform beta
  have ha (beta : (h).root) : |(F (K.thetaRoot beta)).val ell| = |(F beta).val ell| := by
    rw [centralHalfRoot_theta_residual_coefficient s hs hpos mu hmu hlen hform K F hF ell hell,
      abs_neg]
  have hn (beta : (h).root) : N (K.thetaRoot beta) ↔ N beta :=
    and_congr (by rw [ha]) (hr beta).symm
  have hcount : (Finset.univ.filter N).card = 4 * s := by
    dsimp only [N]
    exact centralCommon_radical_residual_count s hs hpos mu hmu hlen hform F hF ell hell
  have hc := halfChoice_card K.thetaRoot K.thetaRoot_involutive K.chosen N hn
    (fun beta hb ↦ K.chosen_exact beta hb.2
      (centralHalfRoot_residual_not_fixed s hs hpos mu hmu hlen hform K F hF ell hell beta hb.1))
    s hcount
  have hf : K.chosen.filter N = K.chosen.filter (fun beta ↦ |(F beta).val ell| = 1) := by
    apply Finset.filter_congr
    intro beta hb
    exact and_iff_left (K.chosen_mem beta hb).1
  exact (congrArg Finset.card hf).symm.trans hc

end ClassicalFPP.SectionFour
