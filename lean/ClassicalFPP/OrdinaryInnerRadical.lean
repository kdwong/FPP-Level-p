import ClassicalFPP.OrdinaryInductionGeometry
import ClassicalFPP.LeviCartanTriangular

/-! The radical of the chosen inner ordinary parabolic in the content Levi. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry

open SectionFour
attribute [local instance] LieRing.ofAssociativeRing

universe u

variable {A B O T g₀ : Type u}
  [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [CommRing O] [HopfAlgebra ℂ O] [CommRing T] [HopfAlgebra ℂ T]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  {P : CartanPair A g₀} [ρX : P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} {C : BottomLayerCartan D Q}
  {alpha : Module.Dual ℂ D.h} {G : CartanGeometry Q D C alpha}
  (J : InductionGeometry G O T)

local notation "g" => ℂ ⊗[ℝ] g₀
local notation "N" => J.data.inner.parabolicData
local notation "M" => J.data.outer.parabolicData
local notation "uPlus" => positiveRootSubalgebra G.cartan J.ordinaryGrading

/-- The inner Levi retraction has kernel precisely the intersection of the
outer positive radical with the inner parabolic. -/
theorem innerProjection_eq_zero_iff (x : (N).parabolic) :
    (N).projection x = 0 ↔ ((x.val : Q.l) : g) ∈ uPlus := by
  have hx : ((x.val : Q.l) : g) ∈ (M).parabolic :=
    (congrArg (fun p : LieSubalgebra ℂ Q.l ↦ x.val ∈ p) J.inner_parabolic).mp x.property
  let y : (M).parabolic := ⟨x.val.val, hx⟩
  have h := J.inner_outer_retractions x y rfl
  constructor
  · intro hzero
    apply (J.outer_kernel y).mp
    apply Subtype.ext
    rw [← h, hzero]
    rfl
  · intro hy
    have hyzero := (J.outer_kernel y).mpr hy
    apply Subtype.ext
    rw [h, hyzero]
    rfl

/-- The actual inner radical is obtained by intersecting the outer positive
root algebra with the content Levi. The description holds for the ordinary
parabolic chosen jointly with the real Langlands parameter. -/
theorem innerRadicalEmbedding_range :
    LinearMap.range (N).radicalEmbedding = ((uPlus).comap Q.l.incl).toSubmodule := by
  have hle : uPlus ≤ (M).parabolic := by
    rw [J.outer_parabolic]
    change (uPlus).toSubmodule ≤ (nonnegativeRootSubalgebra G.cartan J.ordinaryGrading).toSubmodule
    simp only [positiveRootSubalgebra, nonnegativeRootSubalgebra, LieSubmodule.iSup_toSubmodule]
    exact iSup₂_le fun χ hχ ↦ le_iSup_of_le χ (le_iSup_of_le hχ.le le_rfl)
  ext x
  rw [(N).radical_range]
  change (∃ y : (N).parabolic, (N).projection y = 0 ∧ y.val = x) ↔
    x.val ∈ uPlus
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (J.innerProjection_eq_zero_iff y).mp hy
  · intro hx
    have hx' : x ∈ (N).parabolic := by
      rw [J.inner_parabolic]
      exact hle hx
    let y : (N).parabolic := ⟨x, hx'⟩
    exact ⟨y, (J.innerProjection_eq_zero_iff y).mpr hx, rfl⟩

/-- The embedding into the ambient Lie algebra retains the actual
intersection of the radical with the fine Levi. -/
theorem innerRadicalEmbedding_ambient_range :
    LinearMap.range (Q.l.incl.toLinearMap.comp (N).radicalEmbedding) =
      (uPlus).toSubmodule ⊓ Q.l.toSubmodule := by
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    have hv : (N).radicalEmbedding v ∈ LinearMap.range (N).radicalEmbedding := ⟨v, rfl⟩
    rw [J.innerRadicalEmbedding_range] at hv
    exact ⟨hv, ((N).radicalEmbedding v).property⟩
  · rintro ⟨hu, hl⟩
    have hx : (⟨x, hl⟩ : Q.l) ∈ LinearMap.range (N).radicalEmbedding := by
      rw [J.innerRadicalEmbedding_range]
      exact hu
    obtain ⟨v, hv⟩ := hx
    exact ⟨v, congrArg Subtype.val hv⟩

/-- The common Cartan as a subalgebra of the fine Levi. -/
abbrev innerCartan (_J : InductionGeometry G O T) := G.cartan.comap Q.l.incl

def innerCartanEquiv : G.cartan ≃ₗ⁅ℂ⁆ J.innerCartan where
  toFun x := ⟨⟨x.val, G.cartan_le_levi x.property⟩, x.property⟩
  invFun x := ⟨x.val.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

/-- The ordinary grading is regular on the fine Levi. Its centralizer
there is the common Cartan, including the centre of the Levi. -/
theorem innerCartan_eq_centralizer :
    J.innerCartan = elementCentralizer (J.innerCartanEquiv J.ordinaryGrading).val := by
  ext X
  change X.val ∈ G.cartan ↔ ⁅(J.innerCartanEquiv J.ordinaryGrading).val, X⁆ = 0
  have hzero : ⁅(J.innerCartanEquiv J.ordinaryGrading).val, X⁆ = 0 ↔
      ⁅J.ordinaryGrading.val, X.val⁆ = 0 := by
    constructor
    · exact congrArg (fun x : Q.l ↦ x.val)
    · intro hx
      apply Subtype.ext
      exact hx
  rw [hzero]
  have he : G.cartan = Q.l ⊓ elementCentralizer J.ordinaryGrading.val :=
    G.cartan_eq.trans (congrArg (fun L : LieSubalgebra ℂ g ↦ Q.l ⊓ L)
      J.ordinaryGrading_levi.symm)
  have hm := congrArg (fun L : LieSubalgebra ℂ g ↦ X.val ∈ L) he
  exact (Iff.of_eq hm).trans ⟨And.right, fun hx ↦ ⟨X.property, hx⟩⟩

/-- The strictly negative root algebra in the fine Levi complements the
chosen inner ordinary parabolic. -/
theorem innerParabolic_isCompl_negative :
    IsCompl (N).parabolic.toSubmodule
      ((positiveRootSubalgebra G.cartan (-J.ordinaryGrading)).comap Q.l.incl).toSubmodule := by
  rw [J.inner_parabolic, J.outer_parabolic]
  constructor
  · apply Submodule.disjoint_def.mpr
    intro X hX hX'
    apply Subtype.ext
    have h := (isCompl_positive_nonpositive_rootSubalgebra G.cartan (-J.ordinaryGrading)).disjoint
    change X.val ∈ (nonnegativeRootSubalgebra G.cartan J.ordinaryGrading).toSubmodule at hX
    change X.val ∈ (positiveRootSubalgebra G.cartan (-J.ordinaryGrading)).toSubmodule at hX'
    exact Submodule.disjoint_def.mp h X.val hX' (by simpa only [neg_neg] using hX)
  · rw [codisjoint_iff, sup_comm]
    exact rootTriangular_comap_sup_eq_top G.cartan J.ordinaryGrading Q.l.incl
      Subtype.val_injective (fun X hX ↦ ⟨⟨X, G.cartan_le_levi hX⟩, rfl⟩)

end ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry
