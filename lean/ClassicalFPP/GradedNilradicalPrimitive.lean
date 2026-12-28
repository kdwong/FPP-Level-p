import ClassicalFPP.TopNilradicalCohomology
import ClassicalFPP.HarishChandraSubquotients

noncomputable section

open TauCeti.Comodule ClassicalFPP.LieCochain ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open scoped TensorProduct

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing
universe u v

variable {A₀ B g₀ : Type u} {U : Type v} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup U] [Module ℂ U] [TauCeti.Comodule ℂ B U] [FiniteDimensional ℂ U]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (X : Representations.{u} Q.ambientPair)

local notation "N" => P.k.comap Q.u.incl
local notation "T" => Q.u ⧸ (P.k.comap Q.u.incl).toSubmodule
local notation "J" => Q.nilradicalComplexAtLevi hB X
local notation "E" => Q.nilradicalCochainEval hB X
local notation "F" => Q.nilradicalCochainFiltration hB X
local notation "S" => Q.nilradicalCochainFiltrationSubcomodule hB X hC
local notation "cG" => Q.gradedNilradicalCochainCoaction hB X hC
local notation "s" => Q.transverseRadicalSection
local notation "mix" => mixedCochainRestriction (V := X.V) (N).incl.toLinearMap (s)
local notation "diff" => Q.gradedNilradicalDifferential hB X hC

set_option maxHeartbeats 1800000 in
/-- A rational compact nilradical primitive in a graded term lifts to a
primitive modulo the next filtration term in the nilradical complex. -/
theorem exists_lift_of_gradedNilradicalPrimitive (hred : IsLinearlyReductive.{u} B) (a r : ℕ) :
    letI := ((J).term (a + r)).coaction
    letI := ((J).term (a + r + 1)).coaction
    letI := cG a r
    letI := cG (a + 1) r
    ∀ (f : Hom ℂ B U ((J).term (a + r + 1)).V)
      (_ : ∀ v, f v ∈ F (a + r + 1) r)
      (b : Hom ℂ B U (Cochain N ((⋀[ℂ]^r T) →ₗ[ℂ] X.V) a)),
      (∀ v, mix (a + 1) r ((E (a + r + 1) (f v)).domDomCongr
        (finCongr (Nat.add_right_comm a 1 r).symm)) = diff a r (b v)) →
      ∃ g : Hom ℂ B U ((J).term (a + r)).V,
        (∀ v, g v ∈ F (a + r) r) ∧ ∀ v, f v - (J).d (a + r) (g v) ∈ F (a + r + 1) (r + 1) := by
  let _ := ((J).term (a + r)).coaction
  let _ := ((J).term (a + r + 1)).coaction
  let _ := cG a r
  let _ := cG (a + 1) r
  intro f hf b hb
  let _ := (S (a + r) r).instComodule
  let q := Q.nilradicalGradeProjection hB X hC (s) Q.transverseRadicalSection_mkQ a r
  have hq : Function.Surjective q :=
    Q.nilradicalGradeProjection_surjective hB X hC (s) Q.transverseRadicalSection_mkQ a r
  obtain ⟨g₁, hg₁⟩ := postcompose_surjective hred q hq b
  let g := (S (a + r) r).subtype.comp g₁
  have hg (v : U) : g v ∈ F (a + r) r := (g₁ v).property
  refine ⟨g, hg, ?_⟩
  intro v
  let e : Cochain Q.u X.V (a + r + 1) ≃ₗ[ℂ] Cochain Q.u X.V (a + 1 + r) :=
    AlternatingMap.domDomCongrₗ ℂ (finCongr (Nat.add_right_comm a 1 r).symm)
  let z := f v - (J).d (a + r) (g v)
  let w := (E (a + 1 + r)).symm (e (E (a + r + 1) z))
  have hE : E (a + 1 + r) w = e (E (a + r + 1) z) := (E (a + 1 + r)).apply_symm_apply _
  have hz : z ∈ F (a + r + 1) r :=
    Submodule.sub_mem _ (hf v) (Q.nilradicalDifferential_mem_filtration hB X _ _ (hg v))
  have hw : w ∈ F (a + 1 + r) r := by
    change E (a + 1 + r) w ∈ transverseCochainFiltration (N).toSubmodule (a + 1 + r) r
    exact hE.symm ▸ domDomCongr_mem_transverseCochainFiltration (N).toSubmodule _ hz
  have hgv : mix a r (E (a + r) (g v)) = b v := DFunLike.congr_fun hg₁ v
  have hδ : mix (a + 1) r (e (E (a + r + 1) ((J).d (a + r) (g v)))) = diff a r (b v) := by
    have e' := Q.nilradicalDifferential_mixedRestriction hB X (s) Q.transverseRadicalSection_mkQ
      a r (hg v)
    exact e'.trans (congrArg (fun u ↦ diff a r u) hgv)
  have hm : mix (a + 1) r (E (a + 1 + r) w) = 0 := by
    let A := (mix (a + 1) r).comp (e.toLinearMap.comp (E (a + r + 1)).toLinearMap)
    calc
      _ = A z := congrArg (fun k ↦ mix (a + 1) r k) hE
      _ = A (f v) - A ((J).d (a + r) (g v)) := map_sub A _ _
      _ = 0 := sub_eq_zero.mpr ((hb v).trans hδ.symm)
  have hw' := (Q.nilradicalMixedRestriction_eq_zero_iff hB X (s) Q.transverseRadicalSection_mkQ
    (a + 1) r hw).mp hm
  change E (a + 1 + r) w ∈ transverseCochainFiltration (N).toSubmodule (a + 1 + r) (r + 1) at hw'
  have hback : e.symm (E (a + 1 + r) w) = E (a + r + 1) z :=
    (congrArg (fun k ↦ e.symm k) hE).trans (e.symm_apply_apply _)
  change E (a + r + 1) z ∈ transverseCochainFiltration (N).toSubmodule (a + r + 1) (r + 1)
  exact hback ▸ domDomCongr_mem_transverseCochainFiltration (N).toSubmodule
    (finCongr (Nat.add_right_comm a 1 r).symm).symm hw'

end ClassicalFPP.ProperThetaStableParabolic
