import ClassicalFPP.TopNilradicalValueAction
import ClassicalFPP.TransverseOperatorDimensionShift
import ClassicalFPP.RightBottomLayerInvariantAction

noncomputable section

set_option quotPrecheck false

open CategoryTheory TauCeti.Comodule ClassicalFPP.LieCochain ClassicalFPP.RationalComodule
open ClassicalFPP.Representations Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hB : AlgebraicPointsSeparate B) (X : Representations.{u} Q.ambientPair)

local notation "N" => P.k.comap Q.u.incl
local notation "R" => Q.noncompactRadicalDegree
local notation "J" => Q.nilradicalComplexAtLevi hB X
local notation:max "E" n:arg => Q.nilradicalCochainEval hB X n
local notation:max "F" n:arg => Q.nilradicalCochainFiltration hB X n
local notation:max "ρ" X:arg => UniversalEnvelopingAlgebra.lift ℂ (Representations.action X)
local notation:max "res" a:arg => mixedCochainRestriction (N).incl.toLinearMap Q.transverseRadicalSection a R

/-- The coordinate equivalence carries the coboundary subspace to the
coboundaries in the actual nilradical complex of joint modules. -/
theorem nilradicalCochainEval_mem_coboundaries {n : ℕ} (z : ((J).term n).V) :
    E n z ∈ Q.nilradicalCoboundarySpace X n ↔ z ∈ (J).boundaries n := by
  cases n with
  | zero =>
    change E 0 z ∈ (⊥ : Submodule ℂ (Cochain Q.u X.V 0)) ↔
      z ∈ (⊥ : Submodule ℂ ((J).term 0).V)
    rw [Submodule.mem_bot, Submodule.mem_bot, ← (E 0).map_zero, (E 0).injective.eq_iff]
  | succ n =>
    constructor
    · rintro ⟨f, hf⟩
      obtain ⟨g, rfl⟩ := (E n).surjective f
      refine ⟨g, (E (n + 1)).injective ?_⟩
      exact (Q.nilradicalCochainEval_d hB X n g).trans hf
    · rintro ⟨g, rfl⟩
      exact ⟨E n g, (Q.nilradicalCochainEval_d hB X n g).symm⟩

variable [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
  (hc : ∀ e : B, e * e = e → e = 0 ∨ e = 1)
  (a : fixedEnvelopingSubalgebra P.adjoint P.preservesBracket)

local notation "ξ" => (Q.cohomologicalFixedEnvelopingProjection hA hB hc a).val
local notation "i" => 0 + R
local notation "Z" => (J).cycles i
local notation "Bnd" => (J).boundariesInCycles i
local notation "cl" => (Bnd).projection

/-- The ambient fixed enveloping operator, viewed as a rational
operator on coefficient values for the compact Levi. -/
def nilradicalInvariantValueEnd :
    letI := X.coaction
    Hom ℂ B X.V X.V := by
  let _ := X.coaction
  exact ⟨ρ X a.val, (fixedEnveloping_action_colinear Q.ambient_preservesBracket hB a.val
    (Q.fixedEnveloping_restricts a) X).symm⟩

local notation "p" => Q.nilradicalInvariantValueEnd hB X a
local notation "op" => Q.nilradicalCochainValueEnd hB X p i

/-- The ambient fixed action on coefficients commutes with the compact
nilradical action. -/
theorem nilradicalInvariantValueEnd_commutes (x : N) (w : X.V) :
    p (X.action (Q.u.incl x) w) = X.action (Q.u.incl x) (p w) := by
  have h := congrArg (fun u ↦ ρ X u w)
    (fixedEnveloping_commutes_compact a ⟨Q.u.incl x, x.property⟩).eq
  simpa only [map_mul, Module.End.mul_apply, UniversalEnvelopingAlgebra.lift_ι_apply] using! h

set_option maxHeartbeats 650000 in
/-- On an actual top-transverse cocycle, the class of the ambient action
on its coefficient values is the projected action on the Levi cohomology. -/
theorem nilradicalInvariantValueEnd_top_class
    (z : (Z).asGK.V) (hz : (Z).inclusion z ∈ F i R) :
    let z' : (Z).asGK.V := ⟨op ((Z).inclusion z),
      Q.nilradicalCochainValueEnd_topCycle hB X p
        (Q.nilradicalInvariantValueEnd_commutes hB X a) ((Z).inclusion z) hz z.property⟩
    cl z' = ρ ((J).cohomology i) ξ (cl z) := by
  intro z'
  let w := (Z).inclusion z
  let g := res 0 (E i w)
  have hδ : differential (Q.compactRadicalCochainCoefficient X R).toLinearMap
      (LieAlgebra.ad ℂ N).toLinearMap 0 g = 0 := by
    let e : Cochain Q.u X.V (i + 1) ≃ₗ[ℂ] Cochain Q.u X.V (1 + R) :=
      AlternatingMap.domDomCongrₗ ℂ (finCongr (Nat.add_right_comm 0 1 R).symm)
    have hz₀ : (J).d i w = 0 := z.property
    have he := (congrArg (E (i + 1)) hz₀).trans (map_zero (E (i + 1)))
    have hre := (congrArg e he).trans (map_zero e)
    exact (Q.nilradicalDifferential_mixedRestriction hB X Q.transverseRadicalSection
      Q.transverseRadicalSection_mkQ 0 R hz).symm.trans
      ((congrArg (res 1) hre).trans (map_zero (res 1)))
  let z₁ := ρ (Z).asGK ξ z
  have hi : (Z).inclusion z₁ = ρ ((J).term i) ξ w :=
    enveloping_action_natural (Z).inclusion (Z).inclusion_intertwines.1 ξ z
  have hc₁ : cl z₁ = ρ ((J).cohomology i) ξ (cl z) :=
    enveloping_action_natural cl (Bnd).projection_intertwines.1 ξ z
  have hd := Q.transverseOperatorDifference_degree_zero hB hA hc a X g hδ
  have hE : Q.extendTransverseCochain hB X 0 g = E i w :=
    congrArg (E i) (Q.extendTransverseCochain_restrict_of_top hB X 0 w hz)
  have hm : E i ((Z).inclusion (z₁ - z')) ∈ Q.nilradicalCoboundarySpace X i := by
    have hdiff : E i ((Z).inclusion (z₁ - z')) =
        E i (ρ ((J).term i) ξ w) - (ρ X a.val).compAlternatingMap (E i w) :=
      ((congrArg (E i) (map_sub (Z).inclusion z₁ z')).trans
        (map_sub (E i) ((Z).inclusion z₁) ((Z).inclusion z'))).trans
        (congrArg₂ (· - ·) (congrArg (E i) hi)
          (Q.nilradicalCochainValueEnd_eval hB X p i w))
    apply (congrArg (fun y ↦ y ∈ Q.nilradicalCoboundarySpace X i) hdiff).mpr
    exact (congrArg (fun y : Cochain Q.u X.V i ↦ y ∈ Q.nilradicalCoboundarySpace X i)
      (congrArg₂ (· - ·)
        (congrArg (fun u ↦ E i (ρ ((J).term i) ξ u))
          ((congrArg (E i).symm hE).trans ((E i).symm_apply_apply w)))
        (congrArg (fun y ↦ (ρ X a.val).compAlternatingMap y) hE))).mp hd
  have hmem := (Q.nilradicalCochainEval_mem_coboundaries hB X ((Z).inclusion (z₁ - z'))).mp hm
  have hzmem := ((J).mem_boundariesInCycles_iff i (z₁ - z')).mpr hmem
  let _ := (Z).asGK.coaction
  have hzero : cl (z₁ - z') = 0 := Submodule.Quotient.mk_eq_zero (Bnd).carrier.carrier |>.mpr hzmem
  exact (sub_eq_zero.mp ((map_sub cl z₁ z').symm.trans hzero)).symm.trans hc₁

end ClassicalFPP.ProperThetaStableParabolic
