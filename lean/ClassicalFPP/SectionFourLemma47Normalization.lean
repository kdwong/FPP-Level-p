import ClassicalFPP.SectionFourLemma47ParabolicPair
import ClassicalFPP.OrdinaryHalfDensityFromTrace
import ClassicalFPP.ProductAdjointAction
import ClassicalFPP.CartanCompactInvariantTrace

/-! Ordinary half-density for the enlarged split flag parabolic. -/

noncomputable section

open LieAlgebra Matrix Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} (d : Fin n → ℝ)

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "B" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate d
local notation "K" => originalSymplecticCartanPair n
local notation "Q" => lemma47SplitAmbientPair d
local notation "L" => lemma47OriginalSplitLeviLie n d
local notation "p" => lemma47OriginalSplitParabolicLie n d
local notation "Pp" => lemma47SplitParabolicPair d
local notation "M" => lemma47SplitLeviPair d
local notation "π" => lemma47OriginalSplitLeviProjection n d

local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
local instance : IsKilling ℂ g := isKilling_complexification
local instance : Module.Flat ℂ B :=
  @Module.Flat.of_free ℂ B _ _ _ (Module.Free.of_divisionRing ℂ B)

theorem lemma47SplitAmbient_preservesBracket :
    EnvelopingCoaction.PreservesBracket (Q).adjoint :=
  corestrict_preserves_bracket (K).adjoint (K).preservesBracket
    (lemma47SplitCompactComplexRestriction d)

/-- The differential on a rational Lie subalgebra of a split compact
restriction is the bracket with its compact tangent. -/
theorem split_adjoint_differential {s : LieSubalgebra ℂ g}
    (S : AlgebraicPair B s) (hS : s.incl.comp S.inclusion = (Q).inclusion)
    (hS' : (s.incl.toLinearMap.rTensor B).comp S.adjoint.coact =
      (Q).adjoint.coact.comp s.incl.toLinearMap)
    (D : AlgebraicGroupLieAlgebra ℂ B) (x : s) :
    LinearMap.tensorComponent (tangentFunctional B D) (S.adjoint.coact x) =
      ⁅S.inclusion D, x⁆ := by
  apply Subtype.val_injective
  let _ := S.adjoint
  let _ := (Q).adjoint
  let f : TauCeti.Comodule.Hom ℂ B s g := ⟨s.incl.toLinearMap, hS'⟩
  have he := differential_natural D f x
  have hx := (LinearMap.congr_fun ((lemma47SplitAdjointModule d).differential D) (x : g)).symm
  have hinc := DFunLike.congr_fun hS D
  exact he.symm.trans (hx.trans
    ((congrArg (fun y : g ↦ ⁅y, (x : g)⁆) hinc).symm.trans
      (LieHom.map_lie s.incl _ _).symm))

private def splitParabolicAdjoint : PairModule (Pp) :=
  PairModule.adjointModule (Pp)
    (EnvelopingCoaction.preservesBracket_of_injective _ _ (lemma47SplitAmbient_preservesBracket d)
      (p).incl Subtype.val_injective (lemma47SplitParabolicPair_adjoint d))
    (split_adjoint_differential d (Pp) (lemma47SplitParabolicPair_inclusion d)
      (lemma47SplitParabolicPair_adjoint d))

private def splitLeviAdjoint : PairModule (M) :=
  PairModule.adjointModule (M)
    (EnvelopingCoaction.preservesBracket_of_injective _ _ (lemma47SplitAmbient_preservesBracket d)
      (L).incl Subtype.val_injective (lemma47SplitLeviPair_adjoint d))
    (split_adjoint_differential d (M) (lemma47SplitLeviPair_inclusion d)
      (lemma47SplitLeviPair_adjoint d))

private theorem splitProjection_inclusion : (π).comp (Pp).inclusion = (M).inclusion := by
  apply LieHom.ext
  intro D
  exact lemma47OriginalSplitLeviProjection_retraction n d ((M).inclusion D)

private def splitRadicalSubmodule : (splitParabolicAdjoint d).StableSubmodule := by
  let X := splitParabolicAdjoint d
  let Y := PairModule.inflate (π) (splitProjection_inclusion d)
    (lemma47SplitParabolicProjection_adjoint d) (splitLeviAdjoint d)
  have hf : X.Intertwines Y (π).toLinearMap :=
    ⟨fun x v ↦ (π).map_lie x v, (lemma47SplitParabolicProjection_adjoint d).symm⟩
  exact PairModule.stableKernel hf

/-- The radical is the kernel of the split parabolic projection, with
its original adjoint action. -/
def lemma47SplitRelativeData :
    RelativeNormalizedInductionData (K).algebraicPair (M) := by
  let U := splitRadicalSubmodule d
  let j := (p).incl.toLinearMap
  let i := j.comp U.inclusion
  have hi : Function.Injective i := Subtype.val_injective.comp Subtype.val_injective
  refine
    { parabolic := (p)
      ambientPair := (Q)
      compact := lemma47SplitCompactPairRestriction d
      parabolicPair := (Pp)
      parabolic_inclusion := lemma47SplitParabolicPair_inclusion d
      parabolic_adjoint := lemma47SplitParabolicPair_adjoint d
      projection := (π)
      projection_inclusion := splitProjection_inclusion d
      projection_adjoint := lemma47SplitParabolicProjection_adjoint d
      radical := U.asPairModule
      radical_finite := FiniteDimensional.of_injective i hi
      radicalEmbedding := i
      radical_injective := hi
      radical_range := ?_
      radical_adjoint := ?_
      radical_action := ?_
      ambient_bracket := lemma47SplitAmbient_preservesBracket d }
  · ext x
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨U.inclusion v, v.property, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨u, hu⟩, rfl⟩
  · have he := U.inclusion_intertwines.2.symm
    change (U.inclusion.rTensor B).comp U.asPairModule.coact =
      (Pp).adjoint.coact.comp U.inclusion at he
    change ((j.comp U.inclusion).rTensor B).comp U.asPairModule.coact =
      (Q).adjoint.coact.comp (j.comp U.inclusion)
    rw [LinearMap.rTensor_comp, LinearMap.comp_assoc, he, ← LinearMap.comp_assoc,
      lemma47SplitParabolicPair_adjoint d, LinearMap.comp_assoc]
  · intros
    rfl

/-- The actual nilradical is defined over the original real form. -/
theorem lemma47SplitRadical_conjugation (v : g)
    (hv : v ∈ LinearMap.range (lemma47SplitRelativeData d).radicalEmbedding) :
    complexificationConjugation (LieAlgebra.Symplectic.sp (Fin n) ℝ) v ∈
      LinearMap.range (lemma47SplitRelativeData d).radicalEmbedding := by
  let c := complexificationConjugation (LieAlgebra.Symplectic.sp (Fin n) ℝ)
  let e := symplecticComplexification (I := Fin n)
  let w := OrdinaryInduction.splitDiagonalWeights (R := ℝ) d
  rw [(lemma47SplitRelativeData d).radical_range] at hv ⊢
  obtain ⟨x, hx, rfl⟩ := hv
  have hc : (e (c x.val)).val = (e x.val).val.map (starRingEnd ℂ) :=
    symplecticComplexification_conjugation n x.val
  have hp : c x.val ∈ (p) := by
    change (e (c x.val)).val.BlockTriangular (fun i ↦ -w i)
    rw [hc]
    intro i j hij
    change star ((e x.val).val i j) = 0
    have hx' : (e x.val).val.BlockTriangular (fun i ↦ -w i) := x.property
    rw [hx' hij, star_zero]
  refine ⟨⟨c x.val, hp⟩, ?_, rfl⟩
  let y : lemma47SplitParabolicMatrixLie (S := ℂ) d := ⟨e x.val, x.property⟩
  let z : lemma47SplitParabolicMatrixLie (S := ℂ) d := ⟨e (c x.val), hp⟩
  have hz (t : (p)) :
      (π) t = 0 ↔ lemma47SplitLeviProjection (S := ℂ) d ⟨e t.val, t.property⟩ = 0 := by
    constructor
    · intro ht
      apply Subtype.ext
      have he := congrArg (fun x : (L) ↦ e x.val) ht
      change e (e.symm (lemma47SplitLeviProjection (S := ℂ) d ⟨e t.val, t.property⟩).val) = e 0 at he
      change (lemma47SplitLeviProjection (S := ℂ) d ⟨e t.val, t.property⟩).val = 0
      simpa only [e.apply_symm_apply, map_zero] using he
    · intro ht
      apply Subtype.ext
      change e.symm (lemma47SplitLeviProjection (S := ℂ) d ⟨e t.val, t.property⟩).val = 0
      rw [ht, show ((0 : lemma47SplitLeviMatrixLie (S := ℂ) d) :
        LieAlgebra.Symplectic.sp (Fin n) ℂ) = 0 from rfl, map_zero]
  have hy : lemma47SplitLeviProjection (S := ℂ) d y = 0 := (hz x).mp hx
  change (π) (⟨c x.val, hp⟩ : (p)) = 0
  apply (hz _).mpr
  change lemma47SplitLeviProjection (S := ℂ) d z = 0
  rw [lemma47SplitLeviProjection_ker]
  intro i j hij
  have hy' := (lemma47SplitLeviProjection_ker d y).mp hy i j hij
  change (e (c x.val)).val i j = 0
  rw [hc, Matrix.map_apply]
  exact (congrArg (starRingEnd ℂ) hy').trans (map_zero _)

/-- The ordinary half-density of the actual split flag parabolic. -/
def lemma47SplitNormalizedData : OrdinaryInduction.NormalizedData (K).algebraicPair (M) := by
  let N := lemma47SplitRelativeData d
  apply OrdinaryInduction.normalizedDataOfTraceZero N
  intro D
  let T := LinearMap.range N.radicalEmbedding
  let E := LinearEquiv.ofInjective N.radicalEmbedding N.radical_injective
  let x : g := (Q).inclusion D
  have hx : complexificationLieEquiv (K).theta x = x :=
    (cartan_compact_iff_theta_fixed (P := (K)) x).mp
      (by
        change x ∈ complexifiedLieSubalgebra (fixedLieSubalgebra (K).theta)
        rw [← (K).range_eq_fixed]
        exact ⟨coordinateTangentMap (lemma47SplitCompactComplexRestriction d) D, rfl⟩)
  let A := N.radical.action (N.parabolicPair.inclusion D)
  let A' := E.conj A
  have hA (t : T) : (A' t : g) = ⁅x, t.val⁆ := by
    have h := N.radical_action (N.parabolicPair.inclusion D) (E.symm t)
    rw [show ((N.parabolicPair.inclusion D : N.parabolic) : g) = x from rfl] at h
    change N.radicalEmbedding (A (E.symm t)) = ⁅x, t.val⁆
    rw [← show N.radicalEmbedding (E.symm t) = t.val from congrArg Subtype.val (E.apply_symm_apply t)]
    exact h
  have htrace := (K).compact_trace_zero_on_real_subspace T
    (lemma47SplitRadical_conjugation d) x hx A' hA
  rw [LinearMap.trace_conj' A E] at htrace
  exact htrace

end ClassicalFPP.SectionFour
