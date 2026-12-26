import ClassicalFPP.SectionThreeModularNormalization
import ClassicalFPP.RetainedImaginaryParameterSpecialization

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme TauCeti
open Langlands.AlgebraicGeometry Langlands.RealCoveringGroups MeasureTheory
open Module
open scoped CategoryTheory.MonObj MonoidalCategory ContDiff Manifold Matrix.Norms.Operator ENNReal

namespace ClassicalFPP.NormalizedParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ
local notation "Model" Q:arg => (Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)
local notation "Chart" Q:arg => 𝓘(ℝ, Model Q)
local notation "Tangent" Q:arg => GroupLieAlgebra (Chart Q) (pt ⟶ Grp.X Q)

local instance nilradicalOver (Q : Grp (Over S)) : Q.X.left.Over S := ⟨Q.X.hom⟩
local instance nilradicalGrpObj (Q : Grp (Over S)) : GrpObj (Q.X.left.asOver S) := Q.grp
local instance nilradicalTopology (Q : Grp (Over S)) :
    TopologicalSpace (pt ⟶ Q.X) := realPointsTopology Q.X.left
local instance nilradicalSmooth (Q : Grp (Over S)) [Smooth Q.X.hom] :
    Smooth (Q.X.left ↘ S) := inferInstanceAs (Smooth Q.X.hom)
local instance nilradicalCharts (Q : Grp (Over S)) [IsAffine Q.X.left] [Smooth Q.X.hom] :
    ChartedSpace (Model Q) (pt ⟶ Q.X) := realPointsChartedSpace Q.X.left
local instance nilradicalLieGroup (Q : Grp (Over S)) [IsAffine Q.X.left] [Smooth Q.X.hom] :
    LieGroup (Chart Q) ∞ (pt ⟶ Q.X) := realPoints_lieGroup Q.X.left
local instance nilradicalT2 (Q : Grp (Over S)) [IsAffine Q.X.left] :
    T2Space (pt ⟶ Q.X) := realPoints_t2Space Q.X.left
local instance nilradicalTopologicalGroup (Q : Grp (Over S)) [IsAffine Q.X.left] :
    IsTopologicalGroup (pt ⟶ Q.X) := realPoints_isTopologicalGroup (G := Q.X.left)
local instance nilradicalFiniteDimensional (Q : Grp (Over S))
    [IsAffine Q.X.left] [Smooth Q.X.hom] : FiniteDimensional ℝ (Tangent Q) :=
  inferInstanceAs (FiniteDimensional ℝ (Model Q))
local instance nilradicalRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

/-- A real eigenbasis counts each weight with its actual multiplicity. -/
theorem determinant_eq_exp_sum_of_weight_basis
    {E Idx : Type*} [AddCommGroup E] [Module ℝ E] [Fintype Idx] [DecidableEq Idx]
    (b : Basis Idx ℝ E) (A : Module.End ℝ E) (weight : Idx → ℝ)
    (he : ∀ i, A (b i) = Real.exp (weight i) • b i) :
    A.det = Real.exp (∑ i, weight i) := by
  have hM : LinearMap.toMatrix b b A = Matrix.diagonal (fun i ↦ Real.exp (weight i)) := by
    ext i j
    rw [LinearMap.toMatrix_apply, he, map_smul]
    by_cases h : i = j <;> simp [h, eq_comm]
  rw [← LinearMap.det_toMatrix b, hM, Matrix.det_diagonal]
  exact (Real.exp_sum Finset.univ weight).symm

/-- Conjugation on an actual normal unipotent subgroup has Haar factor
equal to the exponential of its infinitesimal weight sum. The basis is a
basis of the nilradical itself; no split Cartan hypothesis on the ambient
real Lie algebra, nor any one-dimensionality of root spaces, is used. -/
theorem exists_nilradical_conjugation_haarFactor
    {P G : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom]
    (N : Subobject P) [IsAffine (N : Grp (Over S)).X.left]
    [Smooth (N : Grp (Over S)).X.hom] (hN : IsNormalSubgroupScheme P N)
    (hUn : Langlands.ReductiveGroups.IsUnipotentAlgebraicGroup ℝ
      (N : Grp (Over S)).X.left)
    [MeasurableSpace (pt ⟶ (N : Grp (Over S)).X)]
    [BorelSpace (pt ⟶ (N : Grp (Over S)).X)]
    [LocallyCompactSpace (pt ⟶ (N : Grp (Over S)).X)]
    [SecondCountableTopology (pt ⟶ (N : Grp (Over S)).X)]
    (mE : Measure (Model (N : Grp (Over S)))) [mE.IsAddHaarMeasure]
    (f : P ⟶ G) [IsClosedImmersion (N.arrow ≫ f).hom.hom.left]
    (p : pt ⟶ P.X) (X : Tangent G)
    (hp : realGroupHom f p = lieGroupExp (I := Chart G) X)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (b : Basis Idx ℝ (Tangent (N : Grp (Over S)))) (weight : Idx → ℝ)
    (hweight : ∀ i,
      let D := LieGroups.homLieDifferential (I := Chart (N : Grp (Over S)))
        (J := Chart G) (realGroupHom (N.arrow ≫ f))
      ⁅X, D (b i)⁆ = weight i • D (b i)) :
    ∃ c : (pt ⟶ (N : Grp (Over S)).X) ≃ₜ* (pt ⟶ (N : Grp (Over S)).X),
      ContMDiff (Chart (N : Grp (Over S))) (Chart (N : Grp (Over S))) ∞ c ∧
      ContMDiff (Chart (N : Grp (Over S))) (Chart (N : Grp (Over S))) ∞ c.symm ∧
      (∀ x, realGroupHom N.arrow (c x) = MulAut.conj p (realGroupHom N.arrow x)) ∧
      (mulEquivHaarChar c : ℝ≥0∞) = ENNReal.ofReal (Real.exp (∑ i, weight i)) := by
  let H := (N : Grp (Over S))
  obtain ⟨c, hc, hci, hpoint, hDiff⟩ := exists_smooth_conjugation_realPoints_of_normal N hN f p
  refine ⟨c, hc, hci, hpoint, ?_⟩
  let q := N.arrow ≫ f
  let j := q.hom.hom.left
  let : j.IsOver S := ⟨q.hom.hom.w⟩
  let : IsMonHom (j.asOver S) := by
    change IsMonHom q.hom.hom
    infer_instance
  let D := (LieGroups.homLieDifferential (I := Chart H) (J := Chart G) (realGroupHom q)).toLinearMap
  have hDi : Function.Injective D := injective_mfderiv_realPointsMap_one H.X.left j
  let A := (LieGroups.homLieDifferential (I := Chart H) (J := Chart H)
    c.toMulEquiv.toMonoidHom).toLinearMap
  obtain ⟨n, ρ₀, hρi, hρc⟩ := exists_faithful_continuous_matrixRepresentation G.X.left
  let M := Matrix (Fin n) (Fin n) ℝ
  let : CompleteSpace M := FiniteDimensional.complete ℝ M
  let ρ : (pt ⟶ G.X) →* Mˣ := ρ₀
  have hρ : ContMDiff (Chart G) 𝓘(ℝ, M) ∞ ρ :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom ρ hρc
  let : Finite ρ.ker := by
    rw [ρ.ker_eq_bot_iff.mpr hρi]
    infer_instance
  have hρd := injective_mfderiv_of_finite_ker ρ hρ
  have he (i : Idx) : A (b i) = Real.exp (weight i) • b i := by
    apply hDi
    change D (A (b i)) = D (Real.exp (weight i) • b i)
    calc
      _ = LieGroups.lieAdjoint (I := Chart G) (realGroupHom f p) (D (b i)) := hDiff _
      _ = LieGroups.lieAdjoint (I := Chart G) (lieGroupExp (I := Chart G) X) (D (b i)) := by rw [hp]
      _ = Real.exp (weight i) • D (b i) :=
        lieAdjoint_lieGroupExp_eq_exp_smul_of_lie_eq_smul ρ hρ hρd X (D (b i)) (weight i) (hweight i)
      _ = _ := (map_smul D _ _).symm
  have hdet := determinant_eq_exp_sum_of_weight_basis b A weight he
  let : IsAlgebraicGroup H.X.left S := {
    toIsAffineGroupScheme := { toGrpObj := H.grp, toIsAffineHom := isAffineHom_of_isAffine _ }
    toLocallyOfFiniteType := inferInstanceAs (LocallyOfFiniteType H.X.hom) }
  obtain ⟨m, r, hr⟩ := exists_closedImmersion_generalLinear (k := ℝ) H.X.left
  let r' : H ⟶ GeneralLinear.groupScheme ℝ m := r
  let : IsClosedImmersion r'.hom.hom.left := hr
  rw [unipotent_mulEquivHaarChar_eq_abs_det hUn r' mE c hc hci]
  change ENNReal.ofReal |A.det| = _
  rw [hdet, abs_of_pos (Real.exp_pos _)]

end ClassicalFPP.NormalizedParabolic
