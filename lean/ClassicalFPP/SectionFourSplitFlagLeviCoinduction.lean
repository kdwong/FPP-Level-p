import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedInductionStages
import ClassicalFPP.CoinducedSplitQuotient
import ClassicalFPP.SectionFourTrivialParabolicGroup

/-! The refined parabolic as the inverse image of its Levi intersection. -/

noncomputable section

open Langlands.RealCoveringGroups

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour

variable {n : ℕ}
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "Flag" => symplecticSplitFlagParabolic

/-- The refined parabolic inside a coarser parabolic is the inverse image
of its intersection with the coarser Levi. In particular the refined
parabolic contains the full unipotent radical of the coarser one. -/
theorem splitFlag_refined_eq_comap_leviRetraction (x y : Fin n → ℝ)
    (hmono : ∀ i j, w y i < w y j → w x i < w x j) :
    (Flag x).comap (Flag y).subtype =
      ((Flag x).comap (Flag y ⊓ Flag (-y)).subtype).comap (splitFlagLeviRetraction y) := by
  ext g
  change g.val.val.BlockTriangular (fun i ↦ -w x i) ↔
    (splitFlagLeviRetraction y g).val.val.BlockTriangular (fun i ↦ -w x i)
  constructor
  · intro hg i j hx
    rw [splitFlagLeviRetraction_apply]
    split
    · exact hg hx
    · rfl
  · intro hg i j hx
    have hl : w y i ≤ w y j := by
      apply le_of_not_gt
      intro h
      exact (not_lt_of_gt (neg_lt_neg_iff.mp hx)) (hmono j i h)
    rcases lt_or_eq_of_le hl with hc | hc
    · exact g.property (neg_lt_neg hc)
    · have hzero := hg hx
      rwa [splitFlagLeviRetraction_apply, if_pos hc] at hzero


/-- The intermediate coinduction from a refined flag is the inflation
of coinduction from its intersection with the intermediate Levi, when
the coefficient is inflated from that intersection. -/
def splitFlag_coinducedLeviIntersection
    {k V : Type*} [Semiring k] [AddCommMonoid V] [Module k V]
    (x y : Fin n → ℝ) (hmono : ∀ i j, w y i < w y j → w x i < w x j)
    (δ : Representation k ↥((Flag x).comap (Flag y ⊓ Flag (-y)).subtype) V) :
    let B := (Flag x).comap (Flag y).subtype
    let D := (Flag x).comap (Flag y ⊓ Flag (-y)).subtype
    let r := splitFlagLeviRetraction y
    let rD := (r.comp B.subtype).codRestrict D (fun b ↦ by
      exact (show B = D.comap r from splitFlag_refined_eq_comap_leviRetraction x y hmono).le b.property)
    (Representation.coind B.subtype (δ.comp rD)).Equiv
      ((Representation.coind D.subtype δ).comp r) := by
  intro B D r rD
  let j : ↥(Flag y ⊓ Flag (-y)) →* Flag y := Subgroup.inclusion inf_le_left
  have hj : Function.LeftInverse r j := splitFlagLeviRetraction_retraction y
  have hB : B = D.comap r := splitFlag_refined_eq_comap_leviRetraction x y hmono
  have E (B' : Subgroup (Flag y)) (hB' : B' = D.comap r) :
      let r' := (r.comp B'.subtype).codRestrict D (fun b ↦ by
        exact hB'.le b.property)
      (Representation.coind B'.subtype (δ.comp r')).Equiv
        ((Representation.coind D.subtype δ).comp r) := by
    subst B'
    exact coinducedAlongSplitQuotient r j hj D δ
  exact E B hB


/-- On a refined parabolic the original Levi projection is unchanged
after projecting to a coarser Levi. -/
theorem splitFlagLeviRetraction_eq_via_coarser (x y : Fin n → ℝ)
    (hmono : ∀ i j, w y i < w y j → w x i < w x j)
    (g : Flag y) (hg : g.val ∈ Flag x) :
    let hrg : (splitFlagLeviRetraction y g).val ∈ Flag x :=
      (splitFlag_refined_eq_comap_leviRetraction x y hmono).le hg
    splitFlagLeviRetraction x ⟨g.val, hg⟩ =
      splitFlagLeviRetraction x ⟨(splitFlagLeviRetraction y g).val, hrg⟩ := by
  intro hrg
  apply Subtype.ext
  apply Subtype.ext
  ext i j
  by_cases h : w x i = w x j
  · have hy : w y i = w y j := by
      rcases lt_trichotomy (w y i) (w y j) with hlt | he | hgt
      · exact (ne_of_lt (hmono i j hlt) h).elim
      · exact he
      · exact (ne_of_gt (hmono j i hgt) h).elim
    simp only [splitFlagLeviRetraction_apply, if_pos h, if_pos hy]
  · simp only [splitFlagLeviRetraction_apply, if_neg h]

/-- The kernel of the coarser Levi projection, restricted to the refined
parabolic, is killed by the finer Levi projection. -/
theorem splitFlag_refinedLevi_eq_one_of_coarser_eq_one (x y : Fin n → ℝ)
    (hmono : ∀ i j, w y i < w y j → w x i < w x j)
    (g : Flag y) (hg : g.val ∈ Flag x) (h : splitFlagLeviRetraction y g = 1) :
    splitFlagLeviRetraction x ⟨g.val, hg⟩ = 1 := by
  let hrg : (splitFlagLeviRetraction y g).val ∈ Flag x :=
    (splitFlag_refined_eq_comap_leviRetraction x y hmono).le hg
  have hpoint : (⟨(splitFlagLeviRetraction y g).val, hrg⟩ : Flag x) = 1 :=
    Subtype.ext (congrArg (fun l : ↥(Flag y ⊓ Flag (-y)) ↦ l.val) h)
  rw [splitFlagLeviRetraction_eq_via_coarser x y hmono g hg, hpoint, map_one]

/-- A normalized coefficient on the refined parabolic is pulled back
from the intersection with the coarser Levi, if its untwisted part is
pulled back from the finer Levi and both normalizing characters are
trivial on their respective radical kernels. -/
theorem splitFlag_relativeCoefficient_eq_inflation
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (x y : Fin n → ℝ) (hmono : ∀ i j, w y i < w y j → w x i < w x j)
    (δ : Representation ℂ ↥(Flag x ⊓ Flag (-x)) V)
    (χx : Flag x →* ℂˣ) (χy : Flag y →* ℂˣ)
    (hχx : ∀ g, splitFlagLeviRetraction x g = 1 → χx g = 1)
    (hχy : ∀ g, splitFlagLeviRetraction y g = 1 → χy g = 1) :
    let D := (Flag x).comap (Flag y ⊓ Flag (-y)).subtype
    let r := splitFlagLeviRetraction y
    let j : ↥(Flag y ⊓ Flag (-y)) →* Flag y := Subgroup.inclusion inf_le_left
    let B := D.comap r
    let rD := (r.comp B.subtype).codRestrict D (fun b ↦ b.property)
    let jD := (j.comp D.subtype).codRestrict B (fun d ↦ by
      change r (j d.val) ∈ D
      have hd : r (j d.val) = d.val := splitFlagLeviRetraction_retraction y d.val
      rw [hd]
      exact d.property)
    let i : B →* Flag x := ((Flag y).subtype.comp B.subtype).codRestrict (Flag x)
      (fun b ↦ (splitFlag_refined_eq_comap_leviRetraction x y hmono).ge b.property)
    let χ := (χx.comp i) * (χy.comp B.subtype)⁻¹
    let ρ := scalarCharacterTwist χ (δ.comp ((splitFlagLeviRetraction x).comp i))
    ρ = (ρ.comp jD).comp rD := by
  intro D r j B rD jD i χ ρ
  apply representation_eq_inflation_of_trivial_kernel rD jD
  · intro d
    apply Subtype.ext
    exact splitFlagLeviRetraction_retraction y d.val
  · intro b hb
    have hy : r b.val = 1 := congrArg Subtype.val hb
    have hx : splitFlagLeviRetraction x (i b) = 1 :=
      splitFlag_refinedLevi_eq_one_of_coarser_eq_one x y hmono b.val (i b).property hy
    ext v
    simp [ρ, χ, hx, hχx (i b) hx, hχy b.val hy, scalarCharacterTwist]


section RadicalSupport

open Matrix
local notation "Ax" => Fin n ⊕ Fin n
local notation "G" => Matrix.symplecticGroup (Fin n) ℝ
local notation "M" => Matrix Ax Ax ℝ

/-- The difference from the identity of an element in the radical of a
split flag is supported only on entries of strictly positive degree. -/
theorem splitFlag_radical_sub_one_apply_eq_zero (x : Fin n → ℝ)
    (g : Flag x) (hg : splitFlagLeviRetraction x g = 1)
    (i j : Ax) (hij : ¬ w x j < w x i) : (g.val.val - 1) i j = 0 := by
  rcases lt_or_eq_of_le (le_of_not_gt hij) with h | h
  · have hne : i ≠ j := fun e ↦ (lt_irrefl _ (by simpa only [e] using h))
    change g.val.val i j - (1 : M) i j = 0
    rw [g.property (i := i) (j := j) (neg_lt_neg h), Matrix.one_apply_ne hne, sub_self]
  · have hentry := congrArg (fun v : ↥(Flag x ⊓ Flag (-x)) ↦ v.val.val i j) hg
    rw [splitFlagLeviRetraction_apply, if_pos h] at hentry
    exact sub_eq_zero.mpr hentry

/-- Conversely, a symplectic matrix whose difference from the identity
is supported in strictly positive degrees belongs to the radical. -/
theorem splitFlag_radical_of_sub_one_support (x : Fin n → ℝ) (g : G)
    (h : ∀ i j : Ax, ¬ w x j < w x i → (g.val - 1) i j = 0) :
    ∃ hg : g ∈ Flag x, splitFlagLeviRetraction x ⟨g, hg⟩ = 1 := by
  have hp : g ∈ Flag x := by
    intro i j hij
    have hlt : w x i < w x j := neg_lt_neg_iff.mp hij
    have hne : i ≠ j := fun e ↦ (lt_irrefl _ (by simpa only [e] using hlt))
    have he : g.val i j = (1 : M) i j := sub_eq_zero.mp (h i j (not_lt_of_ge hlt.le))
    rw [he, Matrix.one_apply_ne hne]
  refine ⟨hp, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  ext i j
  rw [splitFlagLeviRetraction_apply]
  by_cases he : w x i = w x j
  · rw [if_pos he]
    exact sub_eq_zero.mp (h i j (not_lt_of_ge he.le))
  · rw [if_neg he]
    exact (Matrix.one_apply_ne (fun e ↦ he (congrArg (w x) e))).symm

/-- In an intersection of the opposite radical of one flag and the
radical of another, a nonzero entry of the difference from the identity
requires a strict reversal of the corresponding signed grades. -/
theorem splitFlag_oppositeRadical_inter_radical_apply_ne_zero (x y : Fin n → ℝ)
    (g : G) (hx : g ∈ Flag (-x)) (hy : g ∈ Flag y)
    (hx₀ : splitFlagLeviRetraction (-x) ⟨g, hx⟩ = 1)
    (hy₀ : splitFlagLeviRetraction y ⟨g, hy⟩ = 1)
    (i j : Ax) (hij : (g.val - 1) i j ≠ 0) : w x i < w x j ∧ w y j < w y i := by
  have hneg (i : Ax) : w (-x) i = -w x i := by
    cases i <;> simp [OrdinaryInduction.splitDiagonalWeights]
  have h₁ : w (-x) j < w (-x) i := by
    by_contra hn
    exact hij (splitFlag_radical_sub_one_apply_eq_zero (-x) ⟨g, hx⟩ hx₀ i j hn)
  rw [hneg j, hneg i, neg_lt_neg_iff] at h₁
  refine ⟨h₁, ?_⟩
  by_contra hn
  exact hij (splitFlag_radical_sub_one_apply_eq_zero y ⟨g, hy⟩ hy₀ i j hn)

/-- An element belongs to the intersection of the old opposite radical
and the new radical precisely when its difference from the identity is
supported on the entries at which the grades reverse strictly. -/
theorem splitFlag_oppositeRadical_inter_radical_iff_support (x y : Fin n → ℝ) (g : G) :
    (∃ hx : g ∈ Flag (-x), ∃ hy : g ∈ Flag y,
      splitFlagLeviRetraction (-x) ⟨g, hx⟩ = 1 ∧ splitFlagLeviRetraction y ⟨g, hy⟩ = 1) ↔
    ∀ i j : Ax, (g.val - 1) i j ≠ 0 → w x i < w x j ∧ w y j < w y i := by
  constructor
  · rintro ⟨hx, hy, hx₀, hy₀⟩ i j h
    exact splitFlag_oppositeRadical_inter_radical_apply_ne_zero x y g hx hy hx₀ hy₀ i j h
  · intro h
    have hneg (i : Ax) : w (-x) i = -w x i := by
      cases i <;> simp [OrdinaryInduction.splitDiagonalWeights]
    obtain ⟨hx, hx₀⟩ := splitFlag_radical_of_sub_one_support (-x) g (fun i j hn ↦ by
      by_contra hz
      exact hn (by simpa only [hneg, neg_lt_neg_iff] using (h i j hz).1))
    obtain ⟨hy, hy₀⟩ := splitFlag_radical_of_sub_one_support y g (fun i j hn ↦ by
      by_contra hz
      exact hn (h i j hz).2)
    exact ⟨hx, hy, hx₀, hy₀⟩

end RadicalSupport

/-- The intersection of the old opposite radical and the new radical
is the image of their intersections with the common coarser Levi. -/
theorem splitFlag_radicalIntersection_eq_map_coarserLevi
    (x x' y : Fin n → ℝ) (hx : Flag (-x) ≤ Flag (-y)) (hx' : Flag x' ≤ Flag y) :
    let N := fun a : Fin n → ℝ ↦ (splitFlagLeviRetraction a).ker.map (Flag a).subtype
    let L := Flag y ⊓ Flag (-y)
    N (-x) ⊓ N x' = ((N (-x)).comap L.subtype ⊓ (N x').comap L.subtype).map L.subtype := by
  intro N L
  ext g
  constructor
  · intro hg
    have h₁ : g ∈ Flag (-y) := by
      obtain ⟨p, _, rfl⟩ := hg.1
      exact hx p.property
    have h₂ : g ∈ Flag y := by
      obtain ⟨p, _, rfl⟩ := hg.2
      exact hx' p.property
    exact ⟨⟨g, h₂, h₁⟩, hg, rfl⟩
  · rintro ⟨l, hl, rfl⟩
    exact hl

end ClassicalFPP.SectionFour
