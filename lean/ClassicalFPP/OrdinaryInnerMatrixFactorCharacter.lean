import ClassicalFPP.OrdinaryInnerCentralProjection
import ClassicalFPP.SectionFourParabolicMatrixCharacter
import ClassicalFPP.SectionFourMatrixLowerTrace

/-! Restriction of the inner Cartan character to an ordered matrix factor. -/

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 950000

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

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "j" => LieSubalgebra.inclusion G.cartan_le_levi
local notation "N" => J.data.inner.parabolicData
local notation "uPlus" => (positiveRootSubalgebra G.cartan J.ordinaryGrading).comap Q.l.incl

/-- A matrix factor in increasing height order has strictly lower
triangular positive part. Both the inclusion into the inner radical and
the projection from the inner radical retain the prescribed Cartan. -/
theorem innerRadical_matrixFactor_positive
    (m : ℕ) {S : Type u} [LieRing S] [LieAlgebra ℂ S]
    (e : (Matrix (Fin m) (Fin m) ℂ × S) ≃ₗ⁅ℂ⁆ Q.l)
    (r : G.cartan →ₗ⁅ℂ⁆ matrixDiagonalLie m)
    (hr : ∀ H : G.cartan, (e.symm ((j) H)).1 = (r H).val)
    (v : Fin m → ℝ) (hv : StrictMono v)
    (hY : (r J.ordinaryGrading).val = Matrix.diagonal (fun a ↦ (v a : ℂ))) :
    (∀ x : matrixLowerStrictLie m, e (x.val, 0) ∈ uPlus) ∧
      (∀ x : uPlus, (e.symm x.val).1 ∈ matrixLowerStrictLie m) := by
  let f := e.toLieHom.comp (LieHom.inl ℂ (Matrix (Fin m) (Fin m) ℂ) S)
  let pr := (LieHom.fst ℂ (Matrix (Fin m) (Fin m) ℂ) S).comp e.symm.toLieHom
  have hbr (H : G.cartan) (x : Matrix (Fin m) (Fin m) ℂ) :
      ⁅(j) H, f x⁆ = f ⁅(r H).val, x⁆ := by
    apply e.symm.injective
    change e.symm ⁅(j) H, e (x, 0)⁆ = e.symm (e (⁅(r H).val, x⁆, 0))
    rw [e.symm.map_lie, e.symm_apply_apply, e.symm_apply_apply]
    change (⁅(e.symm ((j) H)).1, x⁆, ⁅(e.symm ((j) H)).2, (0 : S)⁆) =
      (⁅(r H).val, x⁆, 0)
    rw [hr H, lie_zero]
  constructor
  · let V := (uPlus).toSubmodule.comap
      (f.toLinearMap.comp (matrixLowerStrictLie m).incl.toLinearMap)
    have hb (b : MatrixLowerIndex m) : matrixLowerBasis m b ∈ V := by
      let α : Module.Dual ℂ G.cartan := (matrixLowerWeight m b).comp r.toLinearMap
      have hα : 0 < (α J.ordinaryGrading).re := by
        change 0 < ((r J.ordinaryGrading).val b.val.1 b.val.1 -
          (r J.ordinaryGrading).val b.val.2 b.val.2).re
        rw [hY]
        simp only [Matrix.diagonal_apply_eq, Complex.sub_re, Complex.ofReal_re]
        exact sub_pos.mpr (hv b.property)
      have hx : (f (matrixLowerBasis m b).val).val ∈ rootSpace G.cartan α := by
        apply weightSpace_le_genWeightSpace
        rw [mem_weightSpace]
        intro H
        have he := hbr H (matrixLowerBasis m b).val
        rw [matrixLowerBasis_weight, map_smul] at he
        exact congrArg Subtype.val he
      exact LieSubmodule.mem_iSup_of_mem α (LieSubmodule.mem_iSup_of_mem hα hx)
    have hspan : Submodule.span ℂ (Set.range (matrixLowerBasis m)) ≤ V :=
      Submodule.span_le.mpr (by rintro _ ⟨b, rfl⟩; exact hb b)
    rw [(matrixLowerBasis m).span_eq] at hspan
    intro x
    exact hspan (Submodule.mem_top)
  · have hpr : pr ((j) J.ordinaryGrading) = Matrix.diagonal (fun a ↦ (v a : ℂ)) :=
      (hr J.ordinaryGrading).trans hY
    intro x a b hab
    have hp := positiveRoot_projection_matrixHeight Q G.cartan_le_levi
      J.ordinaryGrading m v pr hpr x
    exact hp a b (not_lt_of_ge (hv.monotone hab))

/-- Restriction to the centre of an ordered matrix factor evaluates its
opposite Cartan projection using precisely the corresponding section of
the common Cartan. This retains the scalar coordinate of the factor. -/
theorem innerCartanCharacter_matrixFactor
    (m : ℕ) {S : Type*} [LieRing S] [LieAlgebra ℂ S]
    (e : (Matrix (Fin m) (Fin m) ℂ × S) ≃ₗ⁅ℂ⁆ Q.l)
    (i : matrixDiagonalLie m →ₗ⁅ℂ⁆ G.cartan)
    (hi : (j).comp i =
      (e.toLieHom.comp (LieHom.inl ℂ (Matrix (Fin m) (Fin m) ℂ) S)).comp
        (matrixDiagonalLie m).incl)
    (hpos : ∀ x : matrixLowerStrictLie m,
      e (x.val, 0) ∈ (positiveRootSubalgebra G.cartan J.ordinaryGrading).comap Q.l.incl)
    (πM : Subalgebra.center ℂ (U (Matrix (Fin m) (Fin m) ℂ)) →ₐ[ℂ] U (matrixDiagonalLie m))
    (hπM : IsMatrixLowerCartanProjection m πM)
    (π : Subalgebra.center ℂ (U Q.l) →ₐ[ℂ] U G.cartan)
    (hπ : ∀ z, z.val - inc j (π z) ∈ J.innerRadicalRightIdeal)
    (X : Representations.{u} Q.leviPair) (η : Module.Dual ℂ G.cartan)
    (hX : HasInfinitesimalCharacter X.action ((cartanEnvelopingEvaluation η).comp π)) :
    HasInfinitesimalCharacter
      (X.action.comp (e.toLieHom.comp (LieHom.inl ℂ (Matrix (Fin m) (Fin m) ℂ) S)))
      ((matrixCartanEvaluation m (fun a ↦ η (i (matrixDiagonalUnit m a)))).comp πM) := by
  let f := e.toLieHom.comp (LieHom.inl ℂ (Matrix (Fin m) (Fin m) ℂ) S)
  let F := parabolicProductFirstCenter Q e
  obtain ⟨_, _, hunique⟩ := J.innerCartanProjection_spec
  have hc : (inc j).comp (inc i) = (inc f).comp (inc (matrixDiagonalLie m).incl) := by
    rw [← TauCeti.UniversalEnvelopingAlgebra.map_comp,
      ← TauCeti.UniversalEnvelopingAlgebra.map_comp, hi]
  have hrep (z : Subalgebra.center ℂ (U (Matrix (Fin m) (Fin m) ℂ))) :
      π (F z) = inc i (πM z) := by
    apply hunique (F z).val _ _ (hπ (F z))
    have hm := envelopingMap_mem_positive_left_span f (matrixLowerStrictLie m)
      ((positiveRootSubalgebra G.cartan J.ordinaryGrading).comap Q.l.incl) hpos (hπM z)
    rw [map_sub, ← parabolicProductFirstCenter_coe Q e z] at hm
    rw [← AlgHom.comp_apply, hc]
    exact hm
  let row := fun a ↦ η (i (matrixDiagonalUnit m a))
  have heval : (cartanEnvelopingEvaluation η).comp (inc i) = matrixCartanEvaluation m row := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro H
    change cartanEnvelopingEvaluation η (inc i (UniversalEnvelopingAlgebra.ι ℂ H)) =
      matrixCartanEvaluation m row (UniversalEnvelopingAlgebra.ι ℂ H)
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι, cartanEnvelopingEvaluation_ι,
      matrixCartanEvaluation, UniversalEnvelopingAlgebra.lift_ι_apply]
    change η (i H) = matrixRowWeight m row H
    rw [matrixDiagonalUnit_span m H]
    simp only [map_sum, map_smul, matrixRowWeight_diagonalUnit]
    rfl
  have he : ((cartanEnvelopingEvaluation η).comp π).comp F =
      (matrixCartanEvaluation m row).comp πM := by
    apply AlgHom.ext
    intro z
    change cartanEnvelopingEvaluation η (π (F z)) =
      matrixCartanEvaluation m row (πM z)
    rw [hrep z, ← AlgHom.comp_apply, heval]
  have h := parabolicProductFirst_hasInfinitesimalCharacter Q m e X.action _ hX
  change HasInfinitesimalCharacter (X.action.comp f)
    (((cartanEnvelopingEvaluation η).comp π).comp F) at h
  rwa [he] at h

/-- On the diagonal section of an ordered matrix factor the inner
half-density is the negative standard matrix half-sum. The complementary
factor contributes zero because the section acts trivially on it. -/
theorem innerHalfDensity_matrixFactor
    (m : ℕ) {S : Type u} [LieRing S] [LieAlgebra ℂ S]
    (e : (Matrix (Fin m) (Fin m) ℂ × S) ≃ₗ⁅ℂ⁆ Q.l)
    (i : matrixDiagonalLie m →ₗ⁅ℂ⁆ G.cartan)
    (hi : (j).comp i =
      (e.toLieHom.comp (LieHom.inl ℂ (Matrix (Fin m) (Fin m) ℂ) S)).comp
        (matrixDiagonalLie m).incl)
    (hNi : ∀ x : matrixLowerStrictLie m, e (x.val, 0) ∈ uPlus)
    (hNr : ∀ x : uPlus, (e.symm x.val).1 ∈ matrixLowerStrictLie m)
    (H : matrixDiagonalLie m) :
    J.data.inner.halfDensity.differential (J.innerCartanLift (i H)) =
      matrixRowWeight m (fun a ↦ -matrixStandardRho m a) H := by
  let R := (N).radical.V
  let L := matrixLowerStrictLie m
  let f := e.toLieHom.comp (LieHom.inl ℂ (Matrix (Fin m) (Fin m) ℂ) S)
  let r := (LieHom.fst ℂ (Matrix (Fin m) (Fin m) ℂ) S).comp e.symm.toLieHom
  let E : R ≃ₗ[ℂ] uPlus :=
    (LinearEquiv.ofInjective (N).radicalEmbedding (N).radical_injective).trans
      (LinearEquiv.ofEq _ _ J.innerRadicalEmbedding_range)
  have hE (v : R) : (E v).val = (N).radicalEmbedding v := rfl
  let l : L →ₗ[ℂ] uPlus :=
    (f.toLinearMap.comp (L).incl.toLinearMap).codRestrict (uPlus).toSubmodule hNi
  let p : R →ₗ[ℂ] L := (r.toLinearMap.comp (N).radicalEmbedding).codRestrict
    (L).toSubmodule (fun v ↦ hNr (E v))
  let s : L →ₗ[ℂ] R := E.symm.toLinearMap.comp l
  have hs (x : L) : (N).radicalEmbedding (s x) = f x.val :=
    (hE (s x)).symm.trans (congrArg Subtype.val (E.apply_symm_apply (l x)))
  have hps : p.comp s = LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change r ((N).radicalEmbedding (s x)) = x.val
    rw [hs]
    exact congrArg Prod.fst (e.symm_apply_apply (x.val, (0 : S)))
  let X := J.innerCartanLift (i H)
  have hX : X.val = f H.val := by
    apply Subtype.ext
    exact (J.innerCartanLift_include (i H)).trans
      (congrArg Subtype.val (DFunLike.congr_fun hi H))
  have hbr (v : Q.l) : ⁅f H.val, v⁆ = f ⁅H.val, r v⁆ := by
    apply e.symm.injective
    change e.symm ⁅e (H.val, 0), v⁆ = e.symm (e (⁅H.val, r v⁆, 0))
    rw [e.symm.map_lie, e.symm_apply_apply, e.symm_apply_apply]
    change (⁅H.val, (e.symm v).1⁆, ⁅(0 : S), (e.symm v).2⁆) =
      (⁅H.val, (e.symm v).1⁆, 0)
    rw [zero_lie]
  let A := matrixLowerCartanAction m H
  have hAction : (N).radical.action X = s.comp (A.comp p) := by
    apply LinearMap.ext
    intro v
    apply (N).radical_injective
    change (N).radicalEmbedding ((N).radical.action X v) =
      (N).radicalEmbedding (s (A (p v)))
    rw [(N).radical_action, hX, hs, hbr, matrixLowerCartanAction_val]
    rfl
  letI : FiniteDimensional ℂ R :=
    FiniteDimensional.of_injective (N).radicalEmbedding (N).radical_injective
  change J.data.inner.halfDensity.differential X = _
  rw [J.data.inner.halfTrace, hAction, LinearMap.trace_comp_comm',
    LinearMap.comp_assoc, hps, LinearMap.comp_id]
  exact matrixLowerCartanAction_half_trace m H

end ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry
