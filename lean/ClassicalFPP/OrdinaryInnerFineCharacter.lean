import SharedGK.Modules.Basic
import AlgebraicFPP.OrdinaryCartanCoinduction
import ClassicalFPP.OrdinaryFineInducingDifferential
import ClassicalFPP.OrdinaryInnerCentralProjection
import ClassicalFPP.OrdinaryInnerHalfDensity
import ClassicalFPP.OrdinaryInducedInfinitesimalCharacter

/-! The infinitesimal character on the prescribed inner ordinary quotient. -/

noncomputable section

open CategoryTheory ModuleCat LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct BigOperators Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry

open SectionFour
attribute [local instance] LieRing.ofAssociativeRing

universe u

variable {A B O T g₀ : Type u}
  [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [CommRing O] [HopfAlgebra ℂ O] [CommRing T] [HopfAlgebra ℂ T]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  {P : CartanPair A g₀} [P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} {C : BottomLayerCartan D Q}
  {alpha : Module.Dual ℂ D.h} {G : CartanGeometry Q D C alpha}
  (J : InductionGeometry G O T)

local notation "g" => ℂ ⊗[ℝ] g₀
local notation "h" => G.cartan
local notation "Y" => J.ordinaryGrading
local notation "N" => J.data.inner
local notation "p" => (N).parabolicData.parabolic
local notation "uPlus" => (positiveRootSubalgebra h Y).comap Q.l.incl
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ

private theorem innerRadical_annihilated_of_brackets
    {V : Type u} [AddCommGroup V] [Module ℂ V]
    (F : p →ₗ[ℂ] V) (hF : ∀ x y : p, F ⁅x, y⁆ = 0) (x : p) (hx : x.val ∈ uPlus) :
    F x = 0 := by
  let f := Q.l.incl.comp (p).incl
  have hle : LinearMap.range (Q.l.incl.toLinearMap.comp (N).parabolicData.radicalEmbedding) ≤
      F.ker.map f.toLinearMap := by
    rw [J.innerRadicalEmbedding_eq_rootSum]
    refine iSup₂_le fun β hβ z hz ↦ ?_
    obtain ⟨hp, hgrade⟩ := (Finset.mem_filter.mp hβ).2
    have hzpos := (rootSpace_le_positiveRootSubalgebra_iff h Y β).mpr hp hz
    have hzlevi : z ∈ Q.l := by
      apply Q.mem_levi_iff_grading_lie_eq_zero.mpr
      have he : ⁅G.fineGrading.val, z⁆ = β.1 G.fineGrading • z :=
        IsKilling.lie_eq_smul_of_mem_rootSpace hz G.fineGrading
      change ⁅G.fineGrading.val, z⁆ = 0
      rw [he, hgrade, zero_smul]
    let zₗ : Q.l := ⟨z, hzlevi⟩
    have hz' : zₗ ∈ LinearMap.range (N).parabolicData.radicalEmbedding := by
      rw [J.innerRadicalEmbedding_range]
      exact hzpos
    rw [(N).parabolicData.radical_range] at hz'
    obtain ⟨y, _, hy⟩ := hz'
    have hy' : y.val.val = z := congrArg Subtype.val hy
    have hbr : ⁅J.innerCartanLift Y, y⁆ = β.1 Y • y := by
      apply Subtype.ext
      apply Subtype.ext
      change ⁅(J.innerCartanLift Y).val.val, y.val.val⁆ = β.1 Y • y.val.val
      rw [J.innerCartanLift_include Y, hy']
      exact IsKilling.lie_eq_smul_of_mem_rootSpace hz Y
    have hzero := hF (J.innerCartanLift Y) y
    rw [hbr, map_smul] at hzero
    have hβ0 : β.1 Y ≠ 0 := fun hb ↦ (ne_of_gt hp) (congrArg Complex.re hb)
    exact ⟨y, LinearMap.mem_ker.mpr ((smul_eq_zero.mp hzero).resolve_left hβ0), hy'⟩
  have hx' : x.val.val ∈ LinearMap.range
      (Q.l.incl.toLinearMap.comp (N).parabolicData.radicalEmbedding) := by
    rw [J.innerRadicalEmbedding_ambient_range]
    exact ⟨hx, x.val.property⟩
  obtain ⟨y, hy, he⟩ := hle hx'
  have hxy : y = x := Subtype.ext (Subtype.ext he)
  exact LinearMap.mem_ker.mp (hxy ▸ hy : x ∈ F.ker)

variable (gamma : Representations.{u} J.cartanPair) (hgamma : IsFineAt gamma (G.lambda - G.rhoU))
  (nu : Module.Dual ℂ G.splitSpace)

local notation "W" => pairCharacterTwist (J.data.innerSplit.character nu) ((N).inflationFunctor.obj gamma)

include hgamma in
private theorem innerFineCoefficient_radical_zero (x : p) (hx : x.val ∈ uPlus) :
    (W).action x = 0 := by
  apply J.innerRadical_annihilated_of_brackets (W).action.toLinearMap _ x hx
  intro x y
  change (W).action ⁅x, y⁆ = 0
  apply LinearMap.ext
  intro v
  rw [(W).action.map_lie]
  simp only [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.zero_apply]
  simp only [J.innerFineCoefficient_action gamma hgamma nu]
  rw [smul_comm, sub_self]

/-- The normalized Cartan parameter of the inner principal series. -/
def innerFineParameter : Module.Dual ℂ h :=
  G.lambda - G.rhoU + nu.comp (J.splitProjection.comp G.cartan.incl.toLinearMap)

include hgamma in
private theorem innerFineCoefficient_weight (H : h) (v : gamma.V) :
    (W).action (J.innerCartanLift H) v =
      ((J.innerFineParameter nu + (1 / 2 : ℂ) •
        ∑ β ∈ J.innerRadicalRoots, β.1.toLinear) H) • v := by
  refine (J.innerFineCoefficient_action_cartan gamma hgamma nu H v).trans ?_
  apply congrArg (fun c : ℂ ↦ c • v)
  rw [J.inner_halfDensity_cartan H]
  simp only [innerFineParameter, LinearMap.comp_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
  rfl

include hgamma in
/-- The specified quotient inherits the complete infinitesimal character
on the fine Levi. The modular half-density cancels the positive half-sum
of that Levi in the opposite Cartan evaluation. -/
theorem innerFineQuotient_hasInfinitesimalCharacter
    (hcentre : ∀ z : Subalgebra.center ℂ (U Q.l),
      (EnvelopingCoaction.comodule Q.leviPair.adjoint Q.levi_preservesBracket).coact z.val =
        z.val ⊗ₜ[ℂ] (1 : B))
    {X : Representations.{u} Q.leviPair} (q : J.data.innerPrincipal gamma nu ⟶ X)
    (hq : Function.Surjective (Representations.linearMap q)) :
    ∃ π : Subalgebra.center ℂ (U Q.l) →ₐ[ℂ] U h,
      (∀ z : Subalgebra.center ℂ (U Q.l),
        z.val - inc (LieSubalgebra.inclusion G.cartan_le_levi) (π z) ∈
          Submodule.span ℂ {v : U Q.l | ∃ (x : uPlus) (w : U Q.l),
            v = ι (x : Q.l) * w}) ∧
      HasInfinitesimalCharacter X.action
        ((cartanEnvelopingEvaluation
          (J.innerFineParameter nu + (1 / 2 : ℂ) • ∑ β ∈ J.innerRadicalRoots, β.1.toLinear)).comp π) := by
  obtain ⟨π, hπ⟩ := J.exists_innerCartanProjection
  refine ⟨π, hπ, (N).quotient_hasInfinitesimalCharacter (J.data.innerSplit.character nu)
    Q.levi_preservesBracket hcentre gamma ?_ q hq⟩
  refine coinduction_character_of_cartan p uPlus (W).action J.innerCartanLift
    (LieSubalgebra.inclusion G.cartan_le_levi)
    (fun H ↦ Subtype.ext (J.innerCartanLift_include H)) ?_
    (J.innerFineParameter nu + (1 / 2 : ℂ) • ∑ β ∈ J.innerRadicalRoots, β.1.toLinear)
    (J.innerFineCoefficient_weight gamma hgamma nu)
    (J.innerFineCoefficient_radical_zero gamma hgamma nu) π hπ
  intro x
  have hx : x.val ∈ LinearMap.range (N).parabolicData.radicalEmbedding := by
    rw [J.innerRadicalEmbedding_range]
    exact x.property
  rw [(N).parabolicData.radical_range] at hx
  obtain ⟨y, _, he⟩ := hx
  exact ⟨y,he⟩

end ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry
