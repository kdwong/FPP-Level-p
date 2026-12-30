import ClassicalFPP.SectionFourTrivialParabolicGroup
import ClassicalFPP.RetainedSymplecticRealTangentMatrices
import ClassicalFPP.SectionFourTrivialIntegralGrading
import ClassicalFPP.RetainedSymplecticDiagonalTorus
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CocharacterFiltrationKernelGeometry
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicTorusRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicImaginaryCentralizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecializationGroupComparison
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SymplecticSchemeSmooth

/-! The cocharacter filtration associated with the real split symplectic flag. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Matrix Opposite WithConv
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups
open Langlands.RealCoveringGroups Langlands.Tori TauCeti
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace ClassicalFPP.SectionFour

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj

local notation "RR" => CommRingCat.of ℝ
local notation "Base" => Spec RR
local notation "pt" => specOver ℝ ℝ

variable {n : ℕ}
local notation "SpG" => symplecticGroupScheme ℝ n
local notation "J₀" => symplecticFormMatrix ℝ n
local notation "j₀" => bilinearStabilizerInclusion J₀
local notation "r₀" => n + n
local notation "E" => Matrix.reindexAlgEquiv ℝ ℝ (finSumFinEquiv.symm : Fin (n + n) ≃ Fin n ⊕ Fin n)

private theorem symplectic_definingRepresentation_closed :
    IsClosedImmersion (j₀).hom.hom.left :=
  CommHopfAlgCat.isClosedImmersion_quotientSpecι
    (GeneralLinear.coordinateHopfAlgebra ℝ r₀) (bilinearStabilizerHopfIdeal J₀)

private theorem symplectic_definingRepresentation_blocks_over
    (R : Type) [CommRing R] [Algebra ℝ R] (p : specOver ℝ R ⟶ (SpG).X) :
    (Matrix.reindexAlgEquiv R R finSumFinEquiv.symm)
      ((GeneralLinear.schemePointsMulEquiv r₀ R (p ≫ (j₀).hom.hom) : Matrix (Fin r₀) (Fin r₀) R)) =
      (symplecticMatrixPointEquiv ℝ R n p).val := by
  rw [← bilinearStabilizerMatrixPointHom_apply]
  exact congrArg (Matrix.reindexAlgEquiv R R finSumFinEquiv.symm)
    (map_bilinearStabilizerGenericMatrix_point R J₀ p).symm

private theorem symplectic_definingRepresentation_blocks (p : pt ⟶ (SpG).X) :
    E ((GeneralLinear.schemePointsMulEquiv r₀ ℝ (p ≫ (j₀).hom.hom) : Matrix (Fin r₀) (Fin r₀) ℝ)) =
      (symplecticMatrixPointEquiv ℝ ℝ n p).val :=
  symplectic_definingRepresentation_blocks_over ℝ p

private abbrev integralDefiningWeight (m : Fin n → ℤ) : Fin r₀ → ℤ :=
  (Sum.elim m (fun i ↦ -m i)) ∘ finSumFinEquiv.symm

/-- The integral signed diagonal weights of the defining representation
come from a cocharacter of the original symplectic group scheme. -/
theorem exists_splitSymplecticIntegralCocharacter (m : Fin n → ℤ) :
    ∃ χ : 𝔾ₘ RR ⟶ SpG, ∀ u : ℝˣ,
      (generalLinearRealPointHom (SpG).X.left r₀ (j₀) (cocharacterRealMap χ u) :
        Matrix (Fin r₀) (Fin r₀) ℝ) =
          Matrix.diagonal (fun i ↦ ((u ^ integralDefiningWeight m i : ℝˣ) : ℝ)) := by
  let b := integralDefiningWeight m
  let χ := generalLinearWeightCocharacter r₀ b 1
  let : IsClosedImmersion (j₀).hom.hom.left := symplectic_definingRepresentation_closed
  have hc (u : ℝˣ) :
      (GeneralLinear.schemePointsMulEquiv r₀ ℝ (cocharacterRealMap χ u) :
        Matrix (Fin r₀) (Fin r₀) ℝ) =
          Matrix.diagonal (fun i ↦ ((u ^ b i : ℝˣ) : ℝ)) := by
    simpa only [χ, inv_one, Units.val_one, Matrix.one_mul, Matrix.mul_one] using
      generalLinearWeightCocharacter_real_matrix r₀ b 1 u
  have hb (u : ℝˣ) :
      E (Matrix.diagonal (fun i ↦ ((u ^ b i : ℝˣ) : ℝ))) =
        symplecticDiagonalMatrix (fun i ↦ u ^ m i) := by
    change (Matrix.diagonal (fun i ↦ ((u ^ b i : ℝˣ) : ℝ))).submatrix
      finSumFinEquiv finSumFinEquiv = _
    rw [Matrix.submatrix_diagonal_equiv]
    unfold symplecticDiagonalMatrix
    congr 1
    funext i
    rcases i with i | i
    · change ((u ^ b (finSumFinEquiv (Sum.inl i)) : ℝˣ) : ℝ) = ((u ^ m i : ℝˣ) : ℝ)
      simp only [b, integralDefiningWeight, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
    · change ((u ^ b (finSumFinEquiv (Sum.inr i)) : ℝˣ) : ℝ) = (((u ^ m i)⁻¹ : ℝˣ) : ℝ)
      simp only [b, integralDefiningWeight, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr,
        _root_.zpow_neg]
  have hGm : IsSplitTorus ℝ (𝔾ₘ RR) := ⟨FGModuleCat.of ℤ ℤ, inferInstance, ⟨Iso.refl _⟩⟩
  have hsquares (p : pt ⟶ (𝔾ₘ RR).X) :
      ∃ q : pt ⟶ (SpG).X, q ≫ (j₀).hom.hom = (p ^ 2 : pt ⟶ (𝔾ₘ RR).X) ≫ χ.hom.hom := by
    let u := characterRealUnit (A := 𝔾ₘ RR) (𝟙 (𝔾ₘ RR)) p
    have hu : gmRealPoint u = p := by
      simpa only [Grp.id_hom_hom, Category.comp_id] using
        gmRealPoint_characterRealUnit (𝟙 (𝔾ₘ RR)) p
    have hs : gmRealPoint (u ^ 2) = (p ^ 2 : pt ⟶ (𝔾ₘ RR).X) := by
      let : Group (pt ⟶ multiplicativeGroup RR) := ((yonedaGrp.obj (𝔾ₘ RR)).obj (op pt)).str
      change gmRealPointHom (u ^ 2) = p ^ 2
      exact (gmRealPointHom.map_pow u 2).trans (congrArg (fun x : pt ⟶ (𝔾ₘ RR).X ↦ x ^ 2) hu)
    let z : Matrix.symplecticGroup (Fin n) ℝ :=
      ⟨symplecticDiagonalMatrix (fun i ↦ (u ^ 2) ^ m i), symplecticDiagonalMatrix_mem _⟩
    let q := (symplecticMatrixPointEquiv ℝ ℝ n).symm z
    refine ⟨q, ?_⟩
    apply (GeneralLinear.schemePointsMulEquiv r₀ ℝ).injective
    apply Units.ext
    apply (E).injective
    rw [symplectic_definingRepresentation_blocks, MulEquiv.apply_symm_apply]
    change z.val = E ((GeneralLinear.schemePointsMulEquiv r₀ ℝ ((p ^ 2 : pt ⟶ (𝔾ₘ RR).X) ≫ χ.hom.hom)).val)
    rw [← hs, ← cocharacterRealMap_apply, hc, hb]
  obtain ⟨d, hd⟩ := exists_groupHom_factor_of_comp_squareRealPoints (𝔾ₘ RR) hGm (j₀) χ hsquares
  have hd' : d.hom.hom ≫ (j₀).hom.hom = χ.hom.hom :=
    congrArg (fun f : 𝔾ₘ RR ⟶ GeneralLinear.groupScheme ℝ r₀ ↦ f.hom.hom) hd
  refine ⟨d, fun u ↦ ?_⟩
  change (GeneralLinear.schemePointsMulEquiv r₀ ℝ ((gmRealPoint u ≫ d.hom.hom) ≫ (j₀).hom.hom)).val = _
  rw [Category.assoc, hd']
  exact hc u

/-- The actual real split flag parabolic and the kernel of its Levi
retraction are the real points of the algebraic filtration subgroup
and its smooth connected normal unipotent specialization kernel. -/
theorem exists_splitSymplecticFlagKernel (c : Fin n → ℝ) :
    ∃ (P : Subobject SpG) (U : Subobject (P : Grp (Over Base))),
      IsClosedSubgroupScheme SpG P ∧ Smooth (P : Grp (Over Base)).X.hom ∧
      Langlands.ReductiveGroups.IsSmoothConnectedUnipotentSubgroup ℝ (P : Grp (Over Base)) U ∧
      IsNormalSubgroupScheme (P : Grp (Over Base)) U ∧
      (∀ x : pt ⟶ (SpG).X, x ∈ subgroupSchemePoints SpG P pt ↔
        symplecticMatrixPointEquiv ℝ ℝ n x ∈ symplecticSplitFlagParabolic c) ∧
      ∀ x : pt ⟶ (SpG).X,
        (∃ u : pt ⟶ (U : Grp (Over Base)).X, u ≫ (U.arrow ≫ P.arrow).hom.hom = x) ↔
          ∃ g : symplecticSplitFlagParabolic c, g.val = symplecticMatrixPointEquiv ℝ ℝ n x ∧
            splitFlagLeviRetraction c g = 1 := by
  classical
  obtain ⟨m, hm⟩ := exists_integral_symplectic_split_grading c
  let b := integralDefiningWeight m
  let w := OrdinaryInduction.splitDiagonalWeights (R := ℝ) c
  let e := (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n + n))
  let ρ := generalLinearPointHom (SpG).X.left r₀ ℝ (j₀)
  have hlt (i j : Fin n ⊕ Fin n) : b (e i) < b (e j) ↔ w i < w j := by
    simpa only [b, integralDefiningWeight, Function.comp_apply, e, Equiv.symm_apply_apply] using hm i j
  have hle (i j : Fin n ⊕ Fin n) : b (e i) ≤ b (e j) ↔ w i ≤ w j := by
    simpa only [not_lt] using not_congr (hlt j i)
  have hentry (p : pt ⟶ (SpG).X) (i j : Fin n ⊕ Fin n) :
      (ρ p : Matrix (Fin r₀) (Fin r₀) ℝ) (e i) (e j) =
        (symplecticMatrixPointEquiv ℝ ℝ n p).val i j := by
    change (E ((GeneralLinear.schemePointsMulEquiv r₀ ℝ (p ≫ (j₀).hom.hom) :
      Matrix (Fin r₀) (Fin r₀) ℝ))) i j = _
    exact congrArg (fun X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ ↦ X i j)
      (symplectic_definingRepresentation_blocks p)
  let : IsClosedImmersion (j₀).hom.hom.left := symplectic_definingRepresentation_closed
  obtain ⟨χ, hχ⟩ := exists_splitSymplecticIntegralCocharacter m
  obtain ⟨P, hP, hpoints⟩ := exists_closedSubgroup_cocharacterFiltration (j₀) b
  obtain ⟨r, _, hr⟩ := exists_cocharacterFiltrationSchemeRetraction (j₀) b P hP hpoints χ hχ
  let K := (P : Grp (Over Base))
  let U := equalizerSubobject r (0 : K ⟶ K)
  have hU := specializationKernel_isSmoothConnectedNormalUnipotentSubgroup (j₀) b P hP hpoints χ hχ r hr
  obtain ⟨_, _, hUpts⟩ := cocharacterFiltrationScheme_specializationKernel (j₀) b P hP hpoints r hr
  have hSmooth : Smooth K.X.hom := by
    let a : ℝˣ := Units.mk0 2 (by norm_num)
    have ha : 1 < (a : ℝ) := by norm_num [a]
    let L := algebraicRealPointCentralizer SpG (cocharacterRealMap χ a)
    let : Smooth (SpG).X.hom := symplecticGroupScheme_smooth ℝ n
    let : Smooth (L : Grp (Over Base)).X.hom :=
      algebraicRealPointCentralizer_smooth_of_diagonal SpG (j₀) _ _ (fun i ↦ Units.ne_zero (a ^ b i)) (hχ a)
    let : Smooth (U : Grp (Over Base)).X.hom := specializationKernel_smooth (j₀) b P hP hpoints r hr
    obtain ⟨s, p, _, hps, hsp, _⟩ :=
      exists_cocharacterFiltrationCentralizerSplitting (j₀) b P hP hpoints χ a ha (hχ a) r hr
    exact specialization_smooth r s p hps hsp
  have hPpts (x : pt ⟶ (SpG).X) : x ∈ subgroupSchemePoints SpG P pt ↔
      symplecticMatrixPointEquiv ℝ ℝ n x ∈ symplecticSplitFlagParabolic c := by
    rw [hpoints ℝ]
    change (ρ x : Matrix (Fin r₀) (Fin r₀) ℝ).BlockTriangular (fun i ↦ -b i) ↔
      (symplecticMatrixPointEquiv ℝ ℝ n x).val.BlockTriangular (fun i ↦ -w i)
    constructor
    · intro hx i j hij
      rw [← hentry]
      exact hx (neg_lt_neg ((hlt i j).mpr (neg_lt_neg_iff.mp hij)))
    · intro hx i j hij
      obtain ⟨i, rfl⟩ := e.surjective i
      obtain ⟨j, rfl⟩ := e.surjective j
      rw [hentry]
      exact hx (neg_lt_neg ((hlt i j).mp (neg_lt_neg_iff.mp hij)))
  have hkernel (g : symplecticSplitFlagParabolic c) :
      splitFlagLeviRetraction c g = 1 ↔
        ∀ i j, w i ≤ w j → g.val.val i j = (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) i j := by
    constructor
    · intro hg i j hij
      rcases lt_or_eq_of_le hij with h | h
      · exact (g.property (neg_lt_neg h)).trans (Matrix.one_apply_ne (fun he ↦ h.ne (congrArg w he))).symm
      · have h' := congrArg (fun z ↦ z.val.val i j) hg
        rwa [splitFlagLeviRetraction_apply, if_pos h] at h'
    · intro hg
      apply Subtype.ext
      apply Subtype.ext
      ext i j
      rw [splitFlagLeviRetraction_apply]
      by_cases h : w i = w j
      · exact (if_pos h).trans (hg i j h.le)
      · exact (if_neg h).trans (Matrix.one_apply_ne (fun he ↦ h (congrArg w he))).symm
  have hkerPts (y : pt ⟶ K.X) (g : symplecticSplitFlagParabolic c)
      (hg : g.val = symplecticMatrixPointEquiv ℝ ℝ n (y ≫ P.arrow.hom.hom)) :
      y ∈ subgroupSchemePoints K U pt ↔ splitFlagLeviRetraction c g = 1 := by
    rw [hUpts ℝ y, hkernel]
    have hcomp (i j : Fin n ⊕ Fin n) :
        (ρ (y ≫ P.arrow.hom.hom) : Matrix (Fin r₀) (Fin r₀) ℝ) (e i) (e j) = g.val.val i j :=
      (hentry _ i j).trans (congrArg (fun z : Matrix.symplecticGroup (Fin n) ℝ ↦ z.val i j) hg.symm)
    have hone (i j : Fin n ⊕ Fin n) :
        (1 : Matrix (Fin r₀) (Fin r₀) ℝ) (e i) (e j) =
          (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) i j := by
      simp [Matrix.one_apply, e.injective.eq_iff]
    constructor
    · intro hy i j hij
      rw [← hcomp, ← hone]
      exact hy _ _ ((hle i j).mpr hij)
    · intro hg' i j hij
      obtain ⟨i, rfl⟩ := e.surjective i
      obtain ⟨j, rfl⟩ := e.surjective j
      rw [hcomp, hone]
      exact hg' i j ((hle i j).mp hij)
  refine ⟨P, U, hP, hSmooth, hU.1, hU.2, hPpts, ?_⟩
  intro x
  constructor
  · rintro ⟨u, rfl⟩
    let y := u ≫ U.arrow.hom.hom
    have hy : y ∈ subgroupSchemePoints K U pt :=
      (mem_subgroupSchemePoints_iff K U pt y).mpr ⟨u, rfl⟩
    have hmem : y ≫ P.arrow.hom.hom ∈ subgroupSchemePoints SpG P pt :=
      (mem_subgroupSchemePoints_iff SpG P pt _).mpr ⟨y, rfl⟩
    let g : symplecticSplitFlagParabolic c := ⟨_, (hPpts _).mp hmem⟩
    rw [Grp.comp_hom_hom, ← Category.assoc]
    exact ⟨g, rfl, (hkerPts y g rfl).mp hy⟩
  · rintro ⟨g, hg, hgr⟩
    have hx : x ∈ subgroupSchemePoints SpG P pt :=
      (hPpts x).mpr (by rw [← hg]; exact g.property)
    obtain ⟨y, hy⟩ := (mem_subgroupSchemePoints_iff SpG P pt x).mp hx
    obtain ⟨u, hu⟩ := (mem_subgroupSchemePoints_iff K U pt y).mp
      ((hkerPts y g (hg.trans (congrArg (symplecticMatrixPointEquiv ℝ ℝ n) hy.symm))).mpr hgr)
    exact ⟨u, by rw [Grp.comp_hom_hom, ← Category.assoc, hu, hy]⟩


section RealPointTopology

open Topology
open scoped Matrix.Norms.Operator

local instance splitSymplecticFlagPointTopology (Q : Grp (Over Base)) : TopologicalSpace (pt ⟶ Q.X) :=
  realPointsTopology Q.X.left

local instance splitSymplecticAmbientPointTopology (a : ℕ) :
    TopologicalSpace (pt ⟶ (symplecticGroupScheme ℝ a).X) :=
  realPointsTopology (symplecticGroupScheme ℝ a).X.left

local instance splitSymplecticSchemePointTopology (Q : Scheme) [Q.Over Base] [GrpObj (Q.asOver Base)] :
    TopologicalSpace (points ℝ Q ℝ) :=
  realPointsTopology Q

private theorem isEmbedding_splitSymplecticMatrixPointEquiv :
    IsEmbedding (fun p : pt ⟶ (SpG).X ↦ symplecticMatrixPointEquiv ℝ ℝ n p) := by
  let : IsClosedImmersion (j₀).hom.hom.left := symplectic_definingRepresentation_closed
  let f := generalLinearRealPointHom (SpG).X.left r₀ (j₀)
  have hf : IsEmbedding f :=
    (isClosedEmbedding_generalLinearRealPointHom (SpG).X.left r₀ (j₀)).isEmbedding
  let e := (finSumFinEquiv.symm : Fin (n + n) ≃ Fin n ⊕ Fin n)
  let F := (Matrix.reindexLinearEquiv ℝ ℝ e e).toContinuousLinearEquiv.toHomeomorph
  let val (p : pt ⟶ (SpG).X) := (symplecticMatrixPointEquiv ℝ ℝ n p).val
  have he : IsEmbedding val := by
    have h : val = F ∘ (Units.val ∘ f) :=
      funext fun p ↦ (symplectic_definingRepresentation_blocks p).symm
    rw [h]
    exact F.isEmbedding.comp ((Units.isOpenEmbedding_val (R := Matrix (Fin r₀) (Fin r₀) ℝ)).isEmbedding.comp hf)
  exact IsEmbedding.subtypeVal.of_comp_iff.mp he

private def mulHomeomorphOfIsEmbedding {A B : Type*} [Monoid A] [Monoid B]
    [TopologicalSpace A] [TopologicalSpace B] (f : A →* B) (hf : IsEmbedding f)
    (hs : Function.Surjective f) : A ≃ₜ* B :=
  let e := MulEquiv.ofBijective f ⟨hf.injective, hs⟩
  let H := e.toEquiv.toHomeomorphOfIsInducing hf.isInducing
  { e with continuous_toFun := H.continuous_toFun, continuous_invFun := H.continuous_invFun }

/-- The identifications with the original real matrix parabolic and the
kernel of its Levi projection preserve the topological group structures
and commute with the kernel inclusion. -/
theorem exists_splitSymplecticFlagKernelRealPoints (c : Fin n → ℝ) :
    ∃ (P : Subobject SpG) (U : Subobject (P : Grp (Over Base))),
      IsClosedSubgroupScheme SpG P ∧ Smooth (P : Grp (Over Base)).X.hom ∧
      Langlands.ReductiveGroups.IsSmoothConnectedUnipotentSubgroup ℝ (P : Grp (Over Base)) U ∧
      IsNormalSubgroupScheme (P : Grp (Over Base)) U ∧
      ∃ (Eₚ : (pt ⟶ (P : Grp (Over Base)).X) ≃ₜ* symplecticSplitFlagParabolic c)
        (Eᵤ : (pt ⟶ (U : Grp (Over Base)).X) ≃ₜ* (splitFlagLeviRetraction c).ker),
        (∀ p, (Eₚ p).val = symplecticMatrixPointEquiv ℝ ℝ n (p ≫ P.arrow.hom.hom)) ∧
        ∀ u, (Eᵤ u).val = Eₚ (u ≫ U.arrow.hom.hom) := by
  obtain ⟨P, U, hP, hSmooth, hU, hnormal, hPpts, hUpts⟩ := exists_splitSymplecticFlagKernel c
  let K := (P : Grp (Over Base))
  let V := (U : Grp (Over Base))
  let s := symplecticMatrixPointEquiv ℝ ℝ n
  let : IsClosedImmersion P.arrow.hom.hom.left := hP
  let : IsClosedImmersion U.arrow.hom.hom.left := hU.choose.1
  let : IsAffine K.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let p : (pt ⟶ K.X) →* (pt ⟶ (SpG).X) := ((yonedaGrp.map P.arrow).app (op pt)).hom
  let u : (pt ⟶ V.X) →* (pt ⟶ K.X) := ((yonedaGrp.map U.arrow).app (op pt)).hom
  have hp : IsEmbedding p := (isClosedEmbedding_realPoints_closedImmersion (H := K.X.left) (G := (SpG).X.left)
      P.arrow.hom.hom).isEmbedding
  have hu : IsEmbedding u := (isClosedEmbedding_realPoints_closedImmersion (H := V.X.left) (G := K.X.left)
      U.arrow.hom.hom).isEmbedding
  have hpMem (x : pt ⟶ K.X) : s (p x) ∈ symplecticSplitFlagParabolic c :=
    (hPpts (p x)).mp ((mem_subgroupSchemePoints_iff SpG P pt (p x)).mpr ⟨x, rfl⟩)
  let p₀ := (s.toMonoidHom.comp p).codRestrict (symplecticSplitFlagParabolic c) hpMem
  have hp₀ : IsEmbedding p₀ :=
    (isEmbedding_splitSymplecticMatrixPointEquiv.comp hp).codRestrict _ hpMem
  have hpSurj : Function.Surjective p₀ := by
    intro g
    let x := s.symm g.val
    obtain ⟨y, hy⟩ := (mem_subgroupSchemePoints_iff SpG P pt x).mp
      ((hPpts x).mpr (by simpa only [x, s, MulEquiv.apply_symm_apply] using g.property))
    refine ⟨y, Subtype.ext ?_⟩
    change s (y ≫ P.arrow.hom.hom) = g.val
    exact (congrArg s hy).trans (s.apply_symm_apply g.val)
  let Eₚ := mulHomeomorphOfIsEmbedding p₀ hp₀ hpSurj
  have huMem (y : pt ⟶ V.X) : p₀ (u y) ∈ (splitFlagLeviRetraction c).ker := by
    obtain ⟨g, hg, hg₀⟩ := (hUpts (p (u y))).mp ⟨y, by
      change y ≫ (U.arrow ≫ P.arrow).hom.hom = (y ≫ U.arrow.hom.hom) ≫ P.arrow.hom.hom
      rw [Grp.comp_hom_hom, Category.assoc]⟩
    have he : p₀ (u y) = g := Subtype.ext hg.symm
    exact he.symm ▸ hg₀
  let u₀ := (p₀.comp u).codRestrict (splitFlagLeviRetraction c).ker huMem
  have hu₀ : IsEmbedding u₀ := (hp₀.comp hu).codRestrict _ huMem
  have huSurj : Function.Surjective u₀ := by
    intro g
    let x := s.symm g.val.val
    obtain ⟨y, hy⟩ := (hUpts x).mpr ⟨g.val, (s.apply_symm_apply g.val.val).symm, g.property⟩
    refine ⟨y, Subtype.ext (Subtype.ext ?_)⟩
    change s ((y ≫ U.arrow.hom.hom) ≫ P.arrow.hom.hom) = g.val.val
    rw [Category.assoc, ← Grp.comp_hom_hom, hy]
    exact s.apply_symm_apply g.val.val
  exact ⟨P, U, hP, hSmooth, hU, hnormal, Eₚ, mulHomeomorphOfIsEmbedding u₀ hu₀ huSurj,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

end RealPointTopology

section DefiningDifferential

open Scheme
open scoped ContDiff Manifold Matrix.Norms.Operator

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj originalCompactComponentsTopology
  originalCompactComponentsSmooth originalCompactComponentsCharted
  originalCompactComponentsLieGroup originalCompactComponentsT2
  finiteDimensionalGroupLieAlgebra

local instance splitSymplecticDefiningSmooth (r : ℕ) : Smooth (symplecticGroupScheme ℝ r).X.hom :=
  symplecticGroupScheme_smooth ℝ r

attribute [local instance] symplecticTangentSmooth symplecticTangentTopology symplecticTangentCharts

local instance splitSymplecticDefiningPointLieGroup (r : ℕ) :
    LieGroup 𝓘(ℝ, Fin (realPointsDimension (symplecticGroupScheme ℝ r).X.left) → ℝ) ∞
      (points ℝ (symplecticGroupScheme ℝ r).X.left ℝ) :=
  realPoints_lieGroup (symplecticGroupScheme ℝ r).X.left

local instance splitSymplecticDefiningPointT2 (r : ℕ) :
    T2Space (points ℝ (symplecticGroupScheme ℝ r).X.left ℝ) :=
  realPoints_t2Space (symplecticGroupScheme ℝ r).X.left

local notation "Chart" Q:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)
local notation "M" => Matrix (Fin r₀) (Fin r₀) ℝ
local notation "ρ" => generalLinearRealPointHom (SpG).X.left r₀ (j₀)

/-- The Lie differential of the defining representation, expressed in
signed coordinates, is the infinitesimal symplectic matrix. -/
theorem splitSymplecticDefiningDifferential_eq (X : GroupLieAlgebra (Chart SpG) (pt ⟶ (SpG).X)) :
    E (LieGroups.unitsLieAlgebraEquiv (A := M)
      (LieGroups.homLieDifferential (I := Chart SpG) (J := 𝓘(ℝ, M)) ρ X)) =
      (realSymplecticTangentMatrixEquiv n X).val := by
  have hρ : ContMDiff (Chart SpG) 𝓘(ℝ, M) ∞ ρ :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom ρ
      (continuous_generalLinearRealPointHom (SpG).X.left r₀ (j₀))
  change E (LieGroups.unitsLieAlgebraEquiv (A := M) (LieGroups.homLieHom ρ hρ X)) = _
  rw [generalLinear_differential_eq_dualNumber_snd (SpG).X.left (j₀) hρ X]
  let q := realPointTangent (SpG).X.left (1 : pt ⟶ (SpG).X) X
  have hq := symplectic_definingRepresentation_blocks_over (DualNumber ℝ) q.val
  ext i j
  exact congrArg (fun B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (DualNumber ℝ) ↦ (B i j).snd) hq

end DefiningDifferential

end ClassicalFPP.SectionFour
