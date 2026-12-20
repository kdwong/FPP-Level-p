import ClassicalFPP.SectionFourOrdinaryPlaneChambers

/-! The half-sum of the independently oriented plane roots. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct BigOperators Classical

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n s j b : ℕ} (hs : 2 * s ≤ n) (hpos : 0 < s)
    (η : Fin n → ℤ) (hη : Antitone η) (hlen : 2 * s + j + b = n)
    (hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

local notation "G" => centralOriginalCartanGeometry s hs hpos η hη hlen hform
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs η
local notation "h" => centralCommonCartan s hs
local notation "z" => centralCommonCartanCoordinates s hs
local notation:max "a" i:arg => centralOrdinaryPlaneAxis hs i

private theorem root_coordinate_difference (i k : Fin n) (hne : i ≠ k) :
    ∃ β : (h).root, ∀ H : h, β.1 H = z H i - z H k := by
  let p : Fin n ⊕ Fin n := .inl i
  let q : Fin n ⊕ Fin n := .inl k
  let v := integerSymplecticRoot p q
  have hv : v ∈ integerSymplecticRootSet n :=
    Finset.mem_image.mpr ⟨(p, q),
      Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
        fun he ↦ hne (Sum.inl.inj he)⟩, rfl⟩
  obtain ⟨β, hβ⟩ := centralCommon_exists_root_of_integerWord s hs v hv
  exact ⟨β, fun H ↦ (hβ H).trans (integerCoordinateFunctional_root z p q H)⟩

private theorem centralOrdinaryOrientedPlaneRoot_exists (ε : Fin s → Bool) (q : Fin s) :
    ∃ β : (h).root, ∀ H : h,
      β.1 H = if ε q then z H (a q) - z H (a q).rev else z H (a q).rev - z H (a q) := by
  have hne : (a q) ≠ (a q).rev := by
    intro he
    exact centralOrdinaryPlaneAxis_rev_not_lt hs q (he ▸ q.isLt)
  cases he : ε q
  · simpa only [he, Bool.false_eq_true, if_false] using
      root_coordinate_difference hs (a q).rev (a q) hne.symm
  · simpa only [he, if_true] using root_coordinate_difference hs (a q) (a q).rev hne

/-- The rank-one positive roots left after ordinary normalization contribute
one signed half-difference per discrete plane. -/
theorem centralOrdinary_refined_rho_sub_halfDensity
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T) (ε : Fin s → Bool)
    (H₀ : h) (hreg : ∀ β : (h).root, (β.1 H₀).re ≠ 0)
    (hsign : ∀ β : (h).root, 0 < (β.1 H₀).re ↔
      0 < (β.1 J.ordinaryGrading).re ∨ (β.1 J.ordinaryGrading).re = 0 ∧
        0 < (β.1 (centralOrdinaryPlaneOrientation hs ε)).re) (H : h) :
    (PositiveCartan.mk (G).cartan H₀ hreg).rho H -
      J.data.outer.halfDensity.differential (J.outerCartanLift H) =
      (1 / 2 : ℂ) * ∑ q : Fin s, if ε q then z H (a q) - z H (a q).rev
        else z H (a q).rev - z H (a q) := by
  let Z := centralOrdinaryPlaneOrientation hs ε
  choose β hβ using centralOrdinaryOrientedPlaneRoot_exists hs ε
  refine (J.refined_rho_sub_halfDensity Z H₀ hreg hsign H).trans ?_
  congr 1
  symm
  refine Finset.sum_bij (fun q _ ↦ β q) ?_ ?_ ?_ (fun q _ ↦ (hβ q H).symm)
  · intro q _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · apply (J.ordinaryGrading_root_re_eq_zero_iff (β q)).mpr
      have hq : (a q).val < s := q.isLt
      have hp : centralPairedAxes s hs (a q) = (a q).rev := by
        rw [centralPairedAxes_apply, if_pos (Or.inl hq)]
      have he := centralRegularSplitCoefficient_paired s hs (a q)
      rw [hp] at he
      let S : h := (G).splitGrading
      have hc (i : Fin n) : z S i = (centralRegularSplitCoefficient s hs i : ℂ) :=
        centralOrdinary_splitGrading_coordinates hs hpos η hη hlen hform i
      change ((β q).1 S).re = 0
      simp only [hβ q S, hc, he, sub_self, ite_self, Complex.zero_re]
    · have hd := centralOrdinaryPlaneOrientation_difference hs ε q
      change 0 < ((β q).1 Z).re
      rw [hβ q Z]
      cases he : ε q
      · simp only [he, Bool.false_eq_true, if_false] at hd ⊢
        rw [← neg_sub, hd]
        norm_num
      · simp only [he, if_true] at hd ⊢
        rw [hd]
        norm_num
  · intro q _ r _ he
    by_contra hn
    have hne : (a r) ≠ (a q) := fun hh ↦ hn (Fin.ext (congrArg Fin.val hh).symm)
    have hlt : (a q).val < s := q.isLt
    have hr : (a r).rev ≠ (a q) := fun hh ↦
      centralOrdinaryPlaneAxis_rev_not_lt hs r (lt_of_eq_of_lt (congrArg Fin.val hh) hlt)
    have hq : (a q).rev ≠ (a q) := fun hh ↦
      centralOrdinaryPlaneAxis_rev_not_lt hs q (lt_of_eq_of_lt (congrArg Fin.val hh) hlt)
    let X := (z).symm (Pi.single (a q) (1 : ℂ))
    have hX : z X = Pi.single (a q) (1 : ℂ) := (z).apply_symm_apply _
    have hv := congrArg (fun α : (h).root ↦ α.1 X) he
    rw [hβ q X, hβ r X, hX, Pi.single_eq_same, Pi.single_eq_of_ne hq,
      Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hr] at hv
    split at hv <;> norm_num at hv
  · intro γ hγ
    obtain ⟨hγ₀, hγpos⟩ := (Finset.mem_filter.mp hγ).2
    change 0 < (γ.1 Z).re at hγpos
    obtain ⟨q, hq | hq⟩ := centralOrdinaryZeroRoot_plane_coordinates hs hpos η hη hlen hform J γ hγ₀
    · have hd := centralOrdinaryPlaneOrientation_difference hs ε q
      have he : ε q = true := by
        have heval := congrArg (fun c : ℂ ↦ 0 < c.re) ((hq Z).trans hd)
        have hp := Eq.mp heval hγpos
        by_cases hb : ε q = true
        · exact hb
        · norm_num [hb] at hp
      refine ⟨q, Finset.mem_univ _, Subtype.ext (LieModule.Weight.ext fun Y ↦ ?_)⟩
      simp only [hβ q Y, he, if_true, hq Y]
    · have hd := centralOrdinaryPlaneOrientation_difference hs ε q
      have he : ε q = false := by
        have hd' := ((hq Z).trans (neg_sub _ _).symm).trans (congrArg Neg.neg hd)
        have heval := congrArg (fun c : ℂ ↦ 0 < c.re) hd'
        have hp := Eq.mp heval hγpos
        by_cases hb : ε q = true
        · norm_num [hb] at hp
        · exact Bool.eq_false_iff.mpr hb
      refine ⟨q, Finset.mem_univ _, Subtype.ext (LieModule.Weight.ext fun Y ↦ ?_)⟩
      simp only [hβ q Y, he, Bool.false_eq_true, if_false, hq Y]

end ClassicalFPP.SectionFour
