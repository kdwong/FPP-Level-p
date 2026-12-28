import ClassicalFPP.CompactTypeGradingSimplicity
import ClassicalFPP.CompactQuotientHighestWeight
import ClassicalFPP.ParabolicCompactGrading
import ClassicalFPP.ComoduleHomCongr

noncomputable section

open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.LieCochain
open scoped TensorProduct

set_option quotPrecheck false
set_option maxHeartbeats 720000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "N" => P.k.comap Q.u.incl
local notation "TM" => Representations.restrictCompact (Q.compactLiePairRestriction hC) T
local notation "OT" => Q.compactOppositeTypeCoefficient hC hB T
local notation "QT" => Q.CompactOppositeNilradicalCoinvariants hC hB (OT)
local notation "cQT" => Q.compactOppositeNilradicalCoinvariantCoaction hC hB (OT)
local notation "H" => Q.compactGradingElement

omit [FiniteDimensional ℂ T.V] in
include hC in
private theorem compactGradingElement_atPoint (p : B →ₐ[ℂ] ℂ) :
    atPoint p (Q.compactLieAtLeviGroup hC).adjoint H = H := by
  apply Subtype.ext
  have hg : atPoint p Q.ambientPair.adjoint (Q.grading : 𝔤) = (Q.grading : 𝔤) := by
    change LinearMap.tensorComponent p.toLinearMap (Q.ambientPair.adjoint.coact (Q.grading : 𝔤)) = _
    rw [Q.compactLevi_fixes_grading, LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply,
      map_one, one_smul]
  exact (atPoint_natural p P.k.incl.toLinearMap (Q.compactLieAtLeviGroup_adjoint hC) H).symm.trans hg

set_option maxHeartbeats 850000 in
private abbrev maximalCompactGradingSubcomodule (z : ℂ) :
    letI : TauCeti.Comodule ℂ B T.V := (OT).coaction
    TauCeti.Subcomodule ℂ B T.V :=
  subcomoduleOfAlgebraicPoints hB (OT).coaction ((T.action H).eigenspace z) (by
    intro p w hw
    apply Module.End.mem_eigenspace_iff.mpr
    rw [Q.compactOppositeTypeCoefficient_coaction hC hB T]
    have e := (TM).atPoint_action p H w
    rw [Q.compactGradingElement_atPoint hC] at e
    exact e.symm.trans ((congrArg (atPoint p (TM).coaction)
      (Module.End.mem_eigenspace_iff.mp hw)).trans (map_smul _ _ _)))

omit [FiniteDimensional ℂ T.V] in
private theorem compactRadical_kills_maximalGrading (z : ℂ)
    (hmax : ∀ t : ℂ, z.re < t.re → (T.action H).eigenspace t = ⊥)
    (w : T.V) (hw : w ∈ (T.action H).eigenspace z) (x : N) :
    T.action (Q.compactRadicalCompactIncl x) w = 0 := by
  let _ := LieRingModule.compLieHom T.V T.action
  let _ := LieModule.compLieHom T.V T.action
  let β := fun t : {s : ℂ // 0 < s.re} ↦ t.val
  have hx : Q.compactRadicalCompactIncl x ∈ ⨆ t, Q.compactGradingAction.eigenspace (β t) := by
    have hle : Q.compactRadicalSubspace ≤ ⨆ t, Q.compactGradingAction.eigenspace (β t) := by
      rw [Q.compactRadicalSubspace_eq_gradingPart]
      exact iSup₂_le fun t ht ↦ le_iSup (fun r ↦ Q.compactGradingAction.eigenspace (β r)) ⟨t, ht⟩
    exact hle x.val.property
  exact SectionSix.positive_grading_annihilates_maximal_eigenspace (V := T.V) H β
    (fun t ↦ t.property) z hmax _ hx w hw

set_option maxHeartbeats 1800000 in
/-- The maximal grading eigenspace provides a rational section of the
opposite compact nilradical quotient. Its image is annihilated by
the positive compact nilradical. -/
theorem exists_compactType_nilradicalSection_of_grading_with_eigenspace
    (hconn : ∀ e : ℂ ⊗[ℝ] A₀, e * e = e → e = 0 ∨ e = 1) (hT : T.IsIrreducible)
    (z : ℂ) (hdiag : (⨆ t : ℂ, (T.action H).eigenspace t) = ⊤)
    (hmax : ∀ t : ℂ, z.re < t.re → (T.action H).eigenspace t = ⊥)
    (hne : (T.action H).eigenspace z ≠ ⊥) :
    letI : TauCeti.Comodule ℂ B T.V := (OT).coaction; letI := cQT
    ∃ s : Hom ℂ B QT T.V, Function.Injective s ∧
      (∀ v, Q.compactType_nilradicalProjection hC hB T (s v) = v) ∧
      (∀ (x : N) (v : QT), T.action (Q.compactRadicalCompactIncl x) (s v) = 0) ∧
      ∀ v : QT, s v ∈ (T.action H).eigenspace z := by
  let _ : TauCeti.Comodule ℂ B T.V := (OT).coaction
  let _ := cQT
  let E := Q.maximalCompactGradingSubcomodule hC hB T z
  let _ := E.instComodule
  let f := (Q.compactType_nilradicalProjection hC hB T).comp E.subtype
  have hzero (w : E) (hw : f w = 0) : w = 0 := by
    apply Subtype.ext
    by_contra hne0
    exact Q.compactType_nilradicalProjection_ne_zero_of_maximal hC hB T z hdiag hmax
      w.val hne0 (Module.End.mem_eigenspace_iff.mp w.property) hw
  have hfi : Function.Injective f := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply hzero
    rw [map_sub, hxy, sub_self]
  have hs := Q.compactType_nilradicalCoinvariants_simple_of_grading hC hB T hconn hT z hdiag hmax hne
  have hfs : Function.Surjective f := by
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hn : f.range ≠ ⊥ := by
      intro he
      have hm : f (⟨w, hw⟩ : E) ∈ f.range := f.mem_range_self _
      rw [he] at hm
      exact hw0 (congrArg Subtype.val (hzero _ (TauCeti.Subcomodule.mem_bot.mp hm)))
    intro x
    exact Hom.mem_range.mp ((hs.2 f.range).resolve_left hn ▸ TauCeti.Subcomodule.mem_top x)
  let e := LinearEquiv.ofBijective f.toLinearMap ⟨hfi, hfs⟩
  let a := comoduleInverse e f.map_coact
  refine ⟨E.subtype.comp a, ?_, ?_, ?_, ?_⟩
  · exact Subtype.val_injective.comp e.symm.injective
  · exact e.apply_symm_apply
  · intro x v
    exact Q.compactRadical_kills_maximalGrading hC T z hmax (a v).val (a v).property x
  · intro v
    exact (a v).property

/-- The rational section from the maximal eigenspace is annihilated by
the positive compact nilradical. -/
theorem exists_compactType_nilradicalSection_of_grading
    (hconn : ∀ e : ℂ ⊗[ℝ] A₀, e * e = e → e = 0 ∨ e = 1) (hT : T.IsIrreducible)
    (z : ℂ) (hdiag : (⨆ t : ℂ, (T.action H).eigenspace t) = ⊤)
    (hmax : ∀ t : ℂ, z.re < t.re → (T.action H).eigenspace t = ⊥)
    (hne : (T.action H).eigenspace z ≠ ⊥) :
    letI : TauCeti.Comodule ℂ B T.V := (OT).coaction; letI := cQT
    ∃ s : Hom ℂ B QT T.V, Function.Injective s ∧
      (∀ v, Q.compactType_nilradicalProjection hC hB T (s v) = v) ∧
      ∀ (x : N) (v : QT), T.action (Q.compactRadicalCompactIncl x) (s v) = 0 := by
  obtain ⟨s, hi, hs, hk, _⟩ := Q.exists_compactType_nilradicalSection_of_grading_with_eigenspace
    hC hB T hconn hT z hdiag hmax hne
  exact ⟨s, hi, hs, hk⟩

end ClassicalFPP.ProperThetaStableParabolic
