import SharedGK.Modules.Basic
import ClassicalFPP.SectionThreeNilradicalNormalization
import ClassicalFPP.SectionThreeModularDirections
import ClassicalFPP.SectionThreeCompactPicture

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme TauCeti
open Langlands.AlgebraicGeometry Langlands.RealCoveringGroups MeasureTheory
open Module
open scoped CategoryTheory.MonObj MonoidalCategory ContDiff Manifold Matrix.Norms.Operator ENNReal NNReal
open scoped TensorProduct

namespace ClassicalFPP.NormalizedParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ
local notation "Model" Q:arg => (Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)
local notation "Chart" Q:arg => 𝓘(ℝ, Model Q)
local notation "Tangent" Q:arg => GroupLieAlgebra (Chart Q) (pt ⟶ Grp.X Q)

local instance parabolicOver (Q : Grp (Over S)) : Q.X.left.Over S := ⟨Q.X.hom⟩
local instance parabolicGrpObj (Q : Grp (Over S)) : GrpObj (Q.X.left.asOver S) := Q.grp
local instance parabolicTopology (Q : Grp (Over S)) :
    TopologicalSpace (pt ⟶ Q.X) := realPointsTopology Q.X.left
local instance parabolicSmooth (Q : Grp (Over S)) [Smooth Q.X.hom] :
    Smooth (Q.X.left ↘ S) := inferInstanceAs (Smooth Q.X.hom)
local instance parabolicCharts (Q : Grp (Over S)) [IsAffine Q.X.left] [Smooth Q.X.hom] :
    ChartedSpace (Model Q) (pt ⟶ Q.X) := realPointsChartedSpace Q.X.left
local instance parabolicLieGroup (Q : Grp (Over S)) [IsAffine Q.X.left] [Smooth Q.X.hom] :
    LieGroup (Chart Q) ∞ (pt ⟶ Q.X) := realPoints_lieGroup Q.X.left
local instance parabolicT2 (Q : Grp (Over S)) [IsAffine Q.X.left] :
    T2Space (pt ⟶ Q.X) := realPoints_t2Space Q.X.left
local instance parabolicTopologicalGroup (Q : Grp (Over S)) [IsAffine Q.X.left] :
    IsTopologicalGroup (pt ⟶ Q.X) := realPoints_isTopologicalGroup (G := Q.X.left)
local instance parabolicFiniteDimensional (Q : Grp (Over S))
    [IsAffine Q.X.left] [Smooth Q.X.hom] : FiniteDimensional ℝ (Tangent Q) :=
  inferInstanceAs (FiniteDimensional ℝ (Model Q))
local instance parabolicRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

private local instance parabolicCompactPartGroup
    {C K EK HK V : Type*} [Group C] [Group K] [TopologicalSpace K]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
    {IK : ModelWithCorners ℝ EK HK} [ChartedSpace HK K]
    [AddCommGroup V] [Module ℂ V]
    (i : C →* K) (δ : Representation ℂ C V) :
    AddCommGroup (smoothLocallyFinitePart IK (Representation.coind i δ)).toSubmodule :=
  Submodule.addCommGroup (R := ℂ) _

private theorem conjugation_differential_intertwines
    {P EP HP U EU HU : Type*} [Group P] [TopologicalSpace P]
    [NormedAddCommGroup EP] [NormedSpace ℝ EP] [CompleteSpace EP]
    [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
    [ChartedSpace HP P] [LieGroup IP ∞ P]
    [Group U] [TopologicalSpace U]
    [NormedAddCommGroup EU] [NormedSpace ℝ EU] [CompleteSpace EU]
    [TopologicalSpace HU] {IU : ModelWithCorners ℝ EU HU}
    [ChartedSpace HU U] [LieGroup IU ∞ U]
    (i : U →* P) (hi : ContMDiff IU IP ∞ i)
    (c : U ≃ₜ* U) (hc : ContMDiff IU IU ∞ c) (p : P)
    (hpoint : ∀ u, i (c u) = MulAut.conj p (i u))
    (Z : GroupLieAlgebra IU U) :
    LieGroups.homLieDifferential (I := IU) (J := IP) i
      (LieGroups.homLieDifferential (I := IU) (J := IU) c.toMulEquiv.toMonoidHom Z) =
        LieGroups.lieAdjoint (I := IP) p (LieGroups.homLieDifferential (I := IU) (J := IP) i Z) := by
  let g := (MulAut.conj p).toMonoidHom
  have hg := LieGroups.contMDiff_conjugation (I := IP) p
  have hcomp : i.comp c.toMulEquiv.toMonoidHom = g.comp i := MonoidHom.ext hpoint
  have hl := LieGroups.homLieDifferential_comp (I := IU) (J := IU) (L := IP)
    c.toMulEquiv.toMonoidHom i hc hi
  have hr := LieGroups.homLieDifferential_comp (I := IU) (J := IP) (L := IP) i g hi hg
  rw [hcomp, hr] at hl
  exact (congrArg (fun D : EU →L[ℝ] EP ↦ D Z) hl).symm

section ParabolicData

variable {P EP HP R : Type*} [Group P] [TopologicalSpace P]
  [IsTopologicalGroup P] [LocallyCompactSpace P] [T2Space P] [SecondCountableTopology P]
  [MeasurableSpace P] [BorelSpace P]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [CompleteSpace EP] [FiniteDimensional ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  [ChartedSpace HP P] [LieGroup IP ∞ P] [BoundarylessManifold IP P]
  [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
  (ρ : P →* Rˣ) (hρ : ContMDiff IP 𝓘(ℝ, R) ∞ ρ)
  (hρi : Function.Injective (LieGroups.homLieDifferential (I := IP) (J := 𝓘(ℝ, R)) ρ))
  {N : Grp (Over S)} [IsAffine N.X.left] [Smooth N.X.hom]
  (hUn : Langlands.ReductiveGroups.IsUnipotentAlgebraicGroup ℝ N.X.left)
  [MeasurableSpace (pt ⟶ N.X)] [BorelSpace (pt ⟶ N.X)]
  [LocallyCompactSpace (pt ⟶ N.X)] [SecondCountableTopology (pt ⟶ N.X)]
  (mE : Measure (Model N)) [mE.IsAddHaarMeasure]
  (i : (pt ⟶ N.X) →* P) (hi : ContMDiff (Chart N) IP ∞ i)
  (hDi : Function.Injective (LieGroups.homLieDifferential (I := Chart N) (J := IP) i))
  {L : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [T2Space L] [LocallyCompactSpace L] [SecondCountableTopology L]
  [MeasurableSpace L] [BorelSpace L]
  (s : L →* P) (e : ((pt ⟶ N.X) × L) ≃ₜ P)
  (he : ∀ n l, e (n, l) = i n * s l)
  (a : L → ((pt ⟶ N.X) ≃ₜ* (pt ⟶ N.X)))
  (ha : ∀ l, ContMDiff (Chart N) (Chart N) ∞ (a l))
  (hai : ∀ l, ContMDiff (Chart N) (Chart N) ∞ (a l).symm)
  (hconj : ∀ l n, i (a l n) = MulAut.conj (s l) (i n))

include ρ hρ hρi hUn mE i hi hDi s e he a ha hai hconj

/-- The half-modular normalization for a smooth Levi--unipotent product.
The parabolic group is an arbitrary real Lie group. Only its nilradical
is realized as a real unipotent group, and the actual conjugation action
and infinitesimal weights determine the normalization. -/
theorem halfModularCharacter_differential_of_split_nilradical_weights
    (l : L) (X : GroupLieAlgebra IP P) (hexp : lieGroupExp (I := IP) X = s l)
    (hcentral : ∀ z : L, Commute l z)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (b : Basis Idx ℝ (Tangent N)) (weight : Idx → ℝ)
    (hweight : ∀ k,
      let D := LieGroups.homLieDifferential (I := Chart N) (J := IP) i
      ⁅X, D (b k)⁆ = weight k • D (b k)) :
    scalarCharacterLieDifferential (halfModularCharacter : P →* ℂˣ)
      (contMDiff_halfModularCharacter (I := IP)) X = (((∑ k, weight k) / 2 : ℝ) : ℂ) := by
  let D := (LieGroups.homLieDifferential (I := Chart N) (J := IP) i).toLinearMap
  let A := (LieGroups.homLieDifferential (I := Chart N) (J := Chart N)
    (a l).toMulEquiv.toMonoidHom).toLinearMap
  have heigen (k : Idx) : A (b k) = Real.exp (weight k) • b k := by
    apply hDi
    change D (A (b k)) = D (Real.exp (weight k) • b k)
    calc
      _ = LieGroups.lieAdjoint (I := IP) (s l) (D (b k)) :=
        conjugation_differential_intertwines i hi (a l) (ha l) (s l) (hconj l) (b k)
      _ = LieGroups.lieAdjoint (I := IP) (lieGroupExp (I := IP) X) (D (b k)) := by rw [hexp]
      _ = Real.exp (weight k) • D (b k) :=
        lieAdjoint_lieGroupExp_eq_exp_smul_of_lie_eq_smul ρ hρ hρi X (D (b k)) (weight k) (hweight k)
      _ = _ := (map_smul D _ _).symm
  have hdet := determinant_eq_exp_sum_of_weight_basis b A weight heigen
  let : IsAlgebraicGroup N.X.left S := {
    toIsAffineGroupScheme := { toGrpObj := N.grp, toIsAffineHom := isAffineHom_of_isAffine _ }
    toLocallyOfFiniteType := inferInstanceAs (LocallyOfFiniteType N.X.hom) }
  obtain ⟨n, r, hr⟩ := exists_closedImmersion_generalLinear (k := ℝ) N.X.left
  let r' : N ⟶ GeneralLinear.groupScheme ℝ n := r
  let : IsClosedImmersion r'.hom.hom.left := hr
  have hHaar : (mulEquivHaarChar (a l) : ℝ≥0∞) =
      ENNReal.ofReal (Real.exp (∑ k, weight k)) := by
    rw [unipotent_mulEquivHaarChar_eq_abs_det hUn r' mE (a l) (ha l) (hai l)]
    change ENNReal.ofReal |A.det| = _
    rw [hdet, abs_of_pos (Real.exp_pos _)]
  have haComm (z : L) (n : pt ⟶ N.X) : s z * i n = i (a z n) * s z := by
    rw [hconj, MulAut.conj_apply, inv_mul_cancel_right]
  have hl : Measure.modularCharacter l = 1 :=
    modularCharacter_eq_one_of_commutes_near_one l Set.univ isOpen_univ (Set.mem_univ _)
      (fun z _ ↦ hcentral z)
  have hm := congrArg (fun r : ℝ≥0 ↦ (r : ℝ≥0∞))
    (modularCharacter_eq_haarChar_mul_of_split i s e he a haComm l)
  have hm' : (Measure.modularCharacter (s l) : ℝ≥0∞) =
      ENNReal.ofReal (Real.exp (∑ k, weight k)) := by
    simpa only [ENNReal.coe_mul, hl, ENNReal.coe_one, mul_one, hHaar] using hm
  rw [← hexp] at hm'
  have hreal : (Measure.modularCharacter (lieGroupExp (I := IP) X) : ℝ) =
      Real.exp (∑ k, weight k) := by
    have h := congrArg ENNReal.toReal hm'
    simpa only [ENNReal.coe_toReal, ENNReal.toReal_ofReal (Real.exp_nonneg _)] using h
  have ht := two_re_halfModularCharacter_differential_eq_of_modular_exp
    (IP := IP) X (∑ k, weight k) hreal
  apply Complex.ext
  · simp only [Complex.ofReal_re]
    linarith
  · simpa only [Complex.ofReal_im] using halfModularCharacter_differential_im_eq_zero X

/-- The actual modular differential on the full parabolic tangent vector
is the restricted-root half-sum on its split component. Compact and
derived Levi directions, and the nontrivially graded nilradical, contribute
zero. No semisimplicity or split Cartan assumption on the ambient group
is used. -/
theorem halfModularCharacter_differential_of_parabolic_decomposition
    (l : L) (X : GroupLieAlgebra IP P) (hexp : lieGroupExp (I := IP) X = s l)
    (hcentral : ∀ z : L, Commute l z)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (b : Basis Idx ℝ (Tangent N)) (weight : Idx → ℝ)
    (hweight : ∀ k,
      let D := LieGroups.homLieDifferential (I := Chart N) (J := IP) i
      ⁅X, D (b k)⁆ = weight k • D (b k))
    {C EC HC : Type*} [Group C] [TopologicalSpace C] [CompactSpace C]
    [NormedAddCommGroup EC] [NormedSpace ℝ EC] [TopologicalSpace HC]
    {IC : ModelWithCorners ℝ EC HC} [ChartedSpace HC C]
    (j : C →* P) (hj : ContMDiff IC IP ∞ j)
    (m : LieSubalgebra ℝ (GroupLieAlgebra IP P))
    (hLevi : m.toSubmodule ≤
      (LieGroups.homLieDifferential (I := IC) (J := IP) j).toLinearMap.range ⊔ bracketSpan m)
    (H : GroupLieAlgebra IP P) (gradingWeight : Idx → ℝ) (hgrade_ne : ∀ k, gradingWeight k ≠ 0)
    (hgrade : ∀ k,
      let D := LieGroups.homLieDifferential (I := Chart N) (J := IP) i
      ⁅H, D (b k)⁆ = gradingWeight k • D (b k))
    (Ym : m) (Yn : Tangent N) (Y : GroupLieAlgebra IP P)
    (hY : Y = Ym + X + LieGroups.homLieDifferential (I := Chart N) (J := IP) i Yn) :
    scalarCharacterLieDifferential (halfModularCharacter : P →* ℂˣ)
      (contMDiff_halfModularCharacter (I := IP)) Y = (((∑ k, weight k) / 2 : ℝ) : ℂ) := by
  let d := scalarCharacterLieDifferential (halfModularCharacter : P →* ℂˣ)
    (contMDiff_halfModularCharacter (I := IP))
  have hm : d Ym = 0 := halfModularCharacter_differential_Levi_eq_zero j hj m hLevi Ym
  have hn := lieCharacter_eq_zero_on_weight_basis_image d
    (LieGroups.homLieDifferential (I := Chart N) (J := IP) i).toLinearMap
    b H gradingWeight hgrade_ne hgrade
  have hnY : d (LieGroups.homLieDifferential (I := Chart N) (J := IP) i Yn) = 0 := hn Yn
  have hs := halfModularCharacter_differential_of_split_nilradical_weights
    ρ hρ hρi hUn mE i hi hDi s e he a ha hai hconj l X hexp hcentral b weight hweight
  change d Y = _
  rw [hY, map_add, map_add, hm, hnY, zero_add, add_zero]
  exact hs

section NormalizationData

variable
    (l : L) (X : GroupLieAlgebra IP P) (hexp : lieGroupExp (I := IP) X = s l)
    (hcentral : ∀ z : L, Commute l z)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (b : Basis Idx ℝ (Tangent N)) (weight : Idx → ℝ)
    (hweight : ∀ k,
      let D := LieGroups.homLieDifferential (I := Chart N) (J := IP) i
      ⁅X, D (b k)⁆ = weight k • D (b k))
    {C EC HC : Type*} [Group C] [TopologicalSpace C] [CompactSpace C]
    [NormedAddCommGroup EC] [NormedSpace ℝ EC] [TopologicalSpace HC]
    {IC : ModelWithCorners ℝ EC HC} [ChartedSpace HC C]
    (j : C →* P) (hj : ContMDiff IC IP ∞ j)
    (m : LieSubalgebra ℝ (GroupLieAlgebra IP P))
    (hLevi : m.toSubmodule ≤
      (LieGroups.homLieDifferential (I := IC) (J := IP) j).toLinearMap.range ⊔ bracketSpan m)
    (H : GroupLieAlgebra IP P) (gradingWeight : Idx → ℝ) (hgrade_ne : ∀ k, gradingWeight k ≠ 0)
    (hgrade : ∀ k,
      let D := LieGroups.homLieDifferential (I := Chart N) (J := IP) i
      ⁅H, D (b k)⁆ = gradingWeight k • D (b k))
    (Ym : m) (Yn : Tangent N) (Y : GroupLieAlgebra IP P)
    (hY : Y = Ym + X + LieGroups.homLieDifferential (I := Chart N) (J := IP) i Yn)

include l X hexp hcentral b weight hweight j hj m hLevi H gradingWeight hgrade_ne hgrade Ym Yn Y hY

/-- The inducing differential in Lemma 3.6, with the actual modular
half-character identified with the nilradical restricted-root half-sum. -/
theorem normalized_inducing_apply_of_nilradical_weights
    {M EM HM V A : Type*} [Group M] [TopologicalSpace M]
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [CompleteSpace EM]
    [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
    [ChartedSpace HM M] [LieGroup IM ∞ M]
    [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (p : P →* M) (hp : ContMDiff IP IM ∞ p)
    (σ : (ℂ ⊗[ℝ] GroupLieAlgebra IM M) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (logA : P →* Multiplicative A)
    (hlog : ContMDiff IP 𝓘(ℝ, A) ∞ (fun x ↦ (logA x).toAdd))
    (ν : A →ₗ[ℝ] ℂ) (v : V) :
    let κ := (halfModularCharacter : P →* ℂˣ)
    let hκ := contMDiff_halfModularCharacter (I := IP)
    let χ := normalizedParameterCharacter κ logA ν
    let hχ := contMDiff_normalizedParameterCharacter κ hκ logA hlog ν
    normalizedParabolicInducingLieAction p hp χ hχ σ (1 ⊗ₜ[ℝ] Y) v =
      σ (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := IP) (J := IM) p Y) v +
        (ν (mvfderiv IP (fun x ↦ (logA x).toAdd) 1 Y) +
          (((∑ k, weight k) / 2 : ℝ) : ℂ)) • v := by
  intro κ hκ χ hχ
  have hn := halfModularCharacter_differential_of_parabolic_decomposition
    ρ hρ hρi hUn mE i hi hDi s e he a ha hai hconj
    l X hexp hcentral b weight hweight j hj m hLevi H gradingWeight hgrade_ne hgrade Ym Yn Y hY
  rw [normalizedParabolicInducingLieAction_real_apply,
    normalizedParameterDifferential_apply κ hκ logA hlog ν Y, hn]
  simp only [add_comm]

/-- Lemma 3.6 with the actual normalized inducing action. The root-sum
normalization is derived from the Levi--unipotent product and brackets,
then substituted into the compact evaluation formula. -/
theorem compact_picture_evaluation_of_nilradical_weights
    {C₀ K EK HK g₀ U V M EM HM A : Type*} [Group C₀] [Group K] [TopologicalSpace K]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
    {IK : ModelWithCorners ℝ EK HK} [ChartedSpace HK K]
    [AddCommGroup g₀] [Module ℝ g₀]
    [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
    [AddCommGroup V] [Module ℂ V]
    [Group M] [TopologicalSpace M]
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [CompleteSpace EM]
    [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
    [ChartedSpace HM M] [LieGroup IM ∞ M]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (iK : C₀ →* K) (δC : Representation ℂ C₀ V) (τ : Representation ℂ K U)
    (hτ : IsSmoothFiniteRepresentation (I := IK) inferInstance τ)
    (α : Representation ℂ K (ℂ ⊗[ℝ] g₀))
    (pIncl : GroupLieAlgebra IP P →ₗ[ℝ] g₀) (kIncl : GroupLieAlgebra IK K →ₗ[ℝ] g₀)
    (p : P →* M) (hp : ContMDiff IP IM ∞ p)
    (σ : (ℂ ⊗[ℝ] GroupLieAlgebra IM M) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (logA : P →* Multiplicative A)
    (hlog : ContMDiff IP 𝓘(ℝ, A) ∞ (fun x ↦ (logA x).toAdd)) (ν : A →ₗ[ℝ] ℂ)
    (Γ : (ℂ ⊗[ℝ] g₀) →ₗ[ℂ]
      Module.End ℂ (smoothLocallyFinitePart IK (Representation.coind iK δC)).toSubmodule)
    (T : τ.IntertwiningMap (smoothLocallyFinitePart IK (Representation.coind iK δC)).toRepresentation)
    (Z : GroupLieAlgebra IK K) (u : U) :
    let κ := (halfModularCharacter : P →* ℂˣ)
    let hκ := contMDiff_halfModularCharacter (I := IP)
    let χ := normalizedParameterCharacter κ logA ν
    let hχ := contMDiff_normalizedParameterCharacter κ hκ logA hlog ν
    let δ := normalizedParabolicInducingLieAction p hp χ hχ σ
    CompactSections.IsCompactInducedLieAction (IK := IK) iK δC α pIncl kIncl δ.toLinearMap Γ →
      (Γ (1 ⊗ₜ[ℝ] (pIncl Y - kIncl Z)) (T u)).val.val 1 =
        -(T (finiteRepresentationDifferential inferInstance τ hτ Z u)).val.val 1 +
          σ (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := IP) (J := IM) p Y) ((T u).val.val 1) +
            (ν (mvfderiv IP (fun x ↦ (logA x).toAdd) 1 Y) +
              (((∑ k, weight k) / 2 : ℝ) : ℂ)) • ((T u).val.val 1) := by
  intro κ hκ χ hχ δ hΓ
  exact CompactSections.normalized_compact_picture_evaluation iK δC τ hτ α pIncl kIncl
    δ.toLinearMap Γ hΓ T Y Z
    (σ (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := IP) (J := IM) p Y))
    (ν (mvfderiv IP (fun x ↦ (logA x).toAdd) 1 Y)) ((((∑ k, weight k) / 2 : ℝ) : ℂ))
    (fun v ↦ normalized_inducing_apply_of_nilradical_weights
      ρ hρ hρi hUn mE i hi hDi s e he a ha hai hconj
      l X hexp hcentral b weight hweight j hj m hLevi H gradingWeight hgrade_ne hgrade
      Ym Yn Y hY p hp σ logA hlog ν v) u

end NormalizationData

end ParabolicData
end ClassicalFPP.NormalizedParabolic
