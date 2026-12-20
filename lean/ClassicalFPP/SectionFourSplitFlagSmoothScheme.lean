import ClassicalFPP.SectionFourTrivialCocharacterScheme
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SymplecticSchemeSmooth
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecializationGroupComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealGroupHomSmooth

/-! Smooth algebraic realization of the symplectic split flag and its Levi retraction. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Matrix Scheme TauCeti
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups
open Langlands.RealCoveringGroups Langlands.Tori
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace ClassicalFPP.SectionFour

attribute [local instance] filtrationSchemeGammaAlgebra filtrationSchemeOver filtrationSchemeGrpObj

local notation "RR" => CommRingCat.of ℝ
local notation "Base" => Spec RR
local notation "pt" => specOver ℝ ℝ

variable {n : ℕ}
local notation "G" => symplecticGroupScheme ℝ n
local notation "Ax" => Fin n ⊕ Fin n
local notation "ρ" => bilinearStabilizerInclusion (symplecticFormMatrix ℝ n)
local notation "E" => symplecticMatrixPointEquiv ℝ ℝ n

/-- The smooth parabolic and Levi schemes realizing a real split flag, with
the corresponding split specialization and its normal unipotent radical. -/
structure SplitFlagSmoothScheme (c : Fin n → ℝ) where
  parabolic : Subobject G
  levi : Subobject G
  retraction : (parabolic : Grp (Over Base)) ⟶ (levi : Grp (Over Base))
  sectionHom : (levi : Grp (Over Base)) ⟶ (parabolic : Grp (Over Base))
  section_over : sectionHom ≫ parabolic.arrow = levi.arrow
  section_retract : sectionHom ≫ retraction = 𝟙 (levi : Grp (Over Base))
  parabolic_closed : IsClosedSubgroupScheme G parabolic
  levi_closed : IsClosedSubgroupScheme G levi
  parabolic_smooth : Smooth (parabolic : Grp (Over Base)).X.hom
  levi_smooth : Smooth (levi : Grp (Over Base)).X.hom
  radical_unipotent : Langlands.ReductiveGroups.IsSmoothConnectedUnipotentSubgroup ℝ
    (parabolic : Grp (Over Base)) (equalizerSubobject (retraction ≫ sectionHom) 0)
  radical_normal : IsNormalSubgroupScheme (parabolic : Grp (Over Base))
    (equalizerSubobject (retraction ≫ sectionHom) 0)
  parabolic_matrix (B : Type) [CommRing B] [Algebra ℝ B] (x : specOver ℝ B ⟶ (G).X) :
    x ∈ subgroupSchemePoints G parabolic (specOver ℝ B) ↔
      (symplecticMatrixPointEquiv ℝ B n x).val.BlockTriangular
        (fun i ↦ -(OrdinaryInduction.splitDiagonalWeights (R := ℝ) c i))
  levi_matrix (B : Type) [CommRing B] [Algebra ℝ B] (x : specOver ℝ B ⟶ (G).X) :
    x ∈ subgroupSchemePoints G levi (specOver ℝ B) ↔
      ∀ i k, OrdinaryInduction.splitDiagonalWeights (R := ℝ) c i ≠
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) c k →
        (symplecticMatrixPointEquiv ℝ B n x).val i k = 0
  retraction_entries (B : Type) [CommRing B] [Algebra ℝ B]
      (x : specOver ℝ B ⟶ (parabolic : Grp (Over Base)).X) (i k : Ax) :
    (symplecticMatrixPointEquiv ℝ B n (x ≫ (retraction ≫ levi.arrow).hom.hom)).val i k =
      if OrdinaryInduction.splitDiagonalWeights (R := ℝ) c i =
          OrdinaryInduction.splitDiagonalWeights (R := ℝ) c k
      then (symplecticMatrixPointEquiv ℝ B n (x ≫ parabolic.arrow.hom.hom)).val i k else 0

theorem symplecticDefiningPoint_entry {B : Type} [CommRing B] [Algebra ℝ B]
    (x : specOver ℝ B ⟶ (G).X) (i k : Ax) :
    (generalLinearPointHom (G).X.left (n + n) B (ρ) x : Matrix (Fin (n+n)) (Fin (n+n)) B)
      (finSumFinEquiv i) (finSumFinEquiv k) = (symplecticMatrixPointEquiv ℝ B n x).val i k := by
  let e := Matrix.reindexAlgEquiv B B (finSumFinEquiv.symm : Fin (n + n) ≃ Ax)
  have h : e ((GeneralLinear.schemePointsMulEquiv (n + n) B (x ≫ (ρ).hom.hom) :
      Matrix (Fin (n + n)) (Fin (n + n)) B)) = (symplecticMatrixPointEquiv ℝ B n x).val := by
    rw [← bilinearStabilizerMatrixPointHom_apply, symplecticMatrixPointEquiv_apply_matrix]
    exact congrArg e (map_bilinearStabilizerGenericMatrix_point B (symplecticFormMatrix ℝ n) x).symm
  exact congrArg (fun M : Matrix Ax Ax B ↦ M i k) h

/-- The stabilizer of any signed real split flag is a smooth algebraic
parabolic with the prescribed matrix Levi projection on real points. -/
theorem exists_splitFlagSmoothScheme (c : Fin n → ℝ) : Nonempty (SplitFlagSmoothScheme c) := by
  classical
  obtain ⟨m, hm⟩ := exists_integral_symplectic_split_grading c
  let e : Ax ≃ Fin (n + n) := finSumFinEquiv
  let b : Fin (n + n) → ℤ := (Sum.elim m (fun i ↦ -m i)) ∘ e.symm
  let w := OrdinaryInduction.splitDiagonalWeights (R := ℝ) c
  have hlt (i k : Ax) : b (e i) < b (e k) ↔ w i < w k := by
    simpa only [b, Function.comp_apply, Equiv.symm_apply_apply] using hm i k
  have heq (i k : Ax) : b (e i) = b (e k) ↔ w i = w k := by
    simp only [le_antisymm_iff, ← not_lt, hlt]
  let : Smooth (G).X.hom := symplecticGroupScheme_smooth ℝ n
  obtain ⟨χ, hχ⟩ := exists_splitSymplecticIntegralCocharacter m
  obtain ⟨P, hP, hp⟩ := exists_closedSubgroup_cocharacterFiltration (ρ) b
  obtain ⟨r, _, hr⟩ := exists_cocharacterFiltrationSchemeRetraction (ρ) b P hP hp χ hχ
  let u : ℝˣ := Units.mk0 2 (by norm_num)
  have hu : 1 < (u : ℝ) := by norm_num [u]
  let L := algebraicRealPointCentralizer G (cocharacterRealMap χ u)
  obtain ⟨j, p, hj, hjp, hpj, _⟩ :=
    exists_cocharacterFiltrationCentralizerSplitting (ρ) b P hP hp χ u hu (hχ u) r hr
  have hLc : IsClosedSubgroupScheme G L := isClosedSubgroupScheme_algebraicRealPointCentralizer G _
  have hL : Smooth (L : Grp (Over Base)).X.hom :=
    algebraicRealPointCentralizer_smooth_of_diagonal G (ρ) (cocharacterRealMap χ u)
      (fun i ↦ ((u ^ b i : ℝˣ) : ℝ)) (fun i ↦ Units.ne_zero _) (hχ u)
  let : Smooth (L : Grp (Over Base)).X.hom := hL
  let : Smooth ((equalizerSubobject r 0 : Subobject (P : Grp (Over Base))) : Grp (Over Base)).X.hom :=
    specializationKernel_smooth (ρ) b P hP hp r hr
  have hPs := specialization_smooth r j p hjp hpj
  have hU := specializationKernel_isSmoothConnectedNormalUnipotentSubgroup (ρ) b P hP hp χ hχ r hr
  have hPar (B : Type) [CommRing B] [Algebra ℝ B] (x : specOver ℝ B ⟶ (G).X) :
      x ∈ subgroupSchemePoints G P (specOver ℝ B) ↔
        (symplecticMatrixPointEquiv ℝ B n x).val.BlockTriangular (fun i ↦ -w i) := by
    rw [hp B]
    change (generalLinearPointHom (G).X.left (n + n) B (ρ) x : Matrix _ _ B).BlockTriangular (fun i ↦ -b i) ↔ _
    constructor
    · intro hx i k hk
      rw [← symplecticDefiningPoint_entry x i k]
      exact hx (i := e i) (j := e k) (neg_lt_neg ((hlt i k).mpr (neg_lt_neg_iff.mp hk)))
    · intro hx i k hk
      obtain ⟨i, rfl⟩ := e.surjective i
      obtain ⟨k, rfl⟩ := e.surjective k
      rw [symplecticDefiningPoint_entry x i k]
      exact hx (neg_lt_neg ((hlt i k).mp (neg_lt_neg_iff.mp hk)))
  have hLevi (B : Type) [CommRing B] [Algebra ℝ B] (x : specOver ℝ B ⟶ (G).X) :
      x ∈ subgroupSchemePoints G L (specOver ℝ B) ↔
        ∀ i k, w i ≠ w k → (symplecticMatrixPointEquiv ℝ B n x).val i k = 0 := by
    have hu' := (zpow_right_strictMono₀ hu).injective
    have hb (i k : Ax) : ((u ^ b (e i) : ℝˣ) : ℝ) = (u ^ b (e k) : ℝˣ) ↔ w i = w k := by
      rw [← heq i k, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, hu'.eq_iff]
    rw [mem_algebraicRealPointCentralizer_iff_diagonal_blocks G (ρ) (cocharacterRealMap χ u)
      _ (hχ u) B x]
    constructor
    · intro hx i k hk
      rw [← symplecticDefiningPoint_entry x i k]
      exact hx _ _ (fun he ↦ hk ((hb i k).mp he))
    · intro hx i k hk
      obtain ⟨i, rfl⟩ := e.surjective i
      obtain ⟨k, rfl⟩ := e.surjective k
      rw [symplecticDefiningPoint_entry x i k]
      exact hx i k (fun he ↦ hk ((hb i k).mpr he))
  refine ⟨⟨P, L, p, j, hj, hpj, hP, hLc, hPs, hL, ?_, ?_, hPar, hLevi, ?_⟩⟩
  · simpa only [hjp] using hU.1
  · simpa only [hjp] using hU.2
  · intro B _ _ x i k
    rw [← symplecticDefiningPoint_entry _ i k, ← symplecticDefiningPoint_entry _ i k,
      show p ≫ L.arrow = r ≫ P.arrow from by rw [← hj, ← Category.assoc, hjp]]
    rw [hr B x (e i) (e k)]
    let v := (generalLinearPointHom (G).X.left (n + n) B (ρ) (x ≫ P.arrow.hom.hom)) (e i) (e k)
    change (if b (e i) = b (e k) then v else 0) = (if w i = w k then v else 0)
    by_cases hh : w i = w k
    · simp only [if_pos ((heq i k).mpr hh), if_pos hh]
    · simp only [if_neg (fun h ↦ hh ((heq i k).mp h)), if_neg hh]

private def schemeRealPointEquiv (P : Subobject G) (K : Subgroup (Matrix.symplecticGroup (Fin n) ℝ))
    (h : ∀ x : pt ⟶ (G).X, x ∈ subgroupSchemePoints G P pt ↔ (E) x ∈ K) :
    (pt ⟶ (P : Grp (Over Base)).X) ≃* K :=
  MulEquiv.ofBijective (((E).toMonoidHom.comp (realGroupHom P.arrow)).codRestrict K
    (fun x ↦ (h _).mp ((mem_subgroupSchemePoints_iff G P pt _).mpr ⟨x, rfl⟩))) (by
      constructor
      · intro x y he
        exact subgroupSchemePoints_injective G P pt ((E).injective (congrArg Subtype.val he))
      · intro y
        let z := (E).symm y.val
        have hz : (E) z ∈ K := by simpa only [z, MulEquiv.apply_symm_apply] using y.property
        obtain ⟨x, hx⟩ := (mem_subgroupSchemePoints_iff G P pt z).mp ((h z).mpr hz)
        refine ⟨x, Subtype.ext ?_⟩
        change (E) (x ≫ P.arrow.hom.hom) = y.val
        rw [hx, show (E) z = y.val from (E).apply_symm_apply y.val])

variable {c : Fin n → ℝ} (S : SplitFlagSmoothScheme c)

theorem SplitFlagSmoothScheme.parabolic_points (x : pt ⟶ (G).X) :
    x ∈ subgroupSchemePoints G S.parabolic pt ↔ (E) x ∈ symplecticSplitFlagParabolic c :=
  S.parabolic_matrix ℝ x

theorem SplitFlagSmoothScheme.levi_points (x : pt ⟶ (G).X) :
    x ∈ subgroupSchemePoints G S.levi pt ↔
      (E) x ∈ symplecticSplitFlagParabolic c ⊓ symplecticSplitFlagParabolic (-c) := by
  rw [mem_symplecticSplitFlagLevi_iff_commute, S.levi_matrix ℝ]
  simpa only [Algebra.algebraMap_self, RingHom.id_apply] using
    (commute_realDiagonal_iff_support (OrdinaryInduction.splitDiagonalWeights (R := ℝ) c) ((E) x).val).symm

/-- The Levi scheme is the centralizer of any real diagonal symplectic
point whose equal-eigenvalue blocks are those of the prescribed flag. -/
theorem SplitFlagSmoothScheme.levi_eq_centralizer_of_diagonal
    (z : pt ⟶ (G).X) (d : Ax → ℝ) (hz : ((E) z).val = Matrix.diagonal d)
    (hd : ∀ i k, d i = d k ↔ OrdinaryInduction.splitDiagonalWeights (R := ℝ) c i =
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) c k) :
    S.levi = algebraicRealPointCentralizer G z := by
  let C := algebraicRealPointCentralizer G z
  let e : Ax ≃ Fin (n + n) := finSumFinEquiv
  let d' := d ∘ e.symm
  have hz' : (generalLinearRealPointHom (G).X.left (n + n) (ρ) z : Matrix _ _ ℝ) = Matrix.diagonal d' := by
    ext i k
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨k, rfl⟩ := e.surjective k
    change (generalLinearPointHom (G).X.left (n + n) ℝ (ρ) z : Matrix _ _ ℝ)
      (finSumFinEquiv i) (finSumFinEquiv k) = Matrix.diagonal d' (e i) (e k)
    rw [symplecticDefiningPoint_entry z i k, hz]
    simp only [Matrix.diagonal_apply, d', Function.comp_apply, Equiv.symm_apply_apply, e.injective.eq_iff]
  have hp (B : Type) [CommRing B] [Algebra ℝ B] (x : specOver ℝ B ⟶ (G).X) :
      x ∈ subgroupSchemePoints G S.levi (specOver ℝ B) ↔ x ∈ subgroupSchemePoints G C (specOver ℝ B) := by
    rw [S.levi_matrix B, mem_algebraicRealPointCentralizer_iff_diagonal_blocks G (ρ) z d' hz']
    have hw (i k : Ax) : d' (e i) = d' (e k) ↔ OrdinaryInduction.splitDiagonalWeights (R := ℝ) c i =
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) c k := by
      simpa only [d', Function.comp_apply, Equiv.symm_apply_apply] using hd i k
    constructor
    · intro h i k hik
      obtain ⟨i, rfl⟩ := e.surjective i
      obtain ⟨k, rfl⟩ := e.surjective k
      rw [symplecticDefiningPoint_entry x i k]
      exact h i k (fun he ↦ hik ((hw i k).mpr he))
    · intro h i k hik
      rw [← symplecticDefiningPoint_entry x i k]
      exact h _ _ (fun he ↦ hik ((hw i k).mp he))
  have hle (U V : Subobject G) (hU : IsClosedSubgroupScheme G U)
      (h : ∀ (B : Type) [CommRing B] [Algebra ℝ B] (x : specOver ℝ B ⟶ (G).X),
        x ∈ subgroupSchemePoints G U (specOver ℝ B) → x ∈ subgroupSchemePoints G V (specOver ℝ B)) :
      U ≤ V := by
    let : IsClosedImmersion U.arrow.hom.hom.left := hU
    let : IsAffine (U : Grp (Over Base)).X.left := isAffine_of_isAffineHom U.arrow.hom.hom.left
    let K := (U : Grp (Over Base))
    let B := Γ(K.X.left, ⊤)
    let A := affineSpecOverIso K.X
    obtain ⟨y, hy⟩ := (mem_subgroupSchemePoints_iff G V (specOver ℝ B) _).mp
      (h B _ ((mem_subgroupSchemePoints_iff G U _ _).mpr ⟨A.hom, rfl⟩))
    let i := V.arrow.hom.hom
    let v := A.inv ≫ y
    have hv : v ≫ i = U.arrow.hom.hom := by
      change (A.inv ≫ y) ≫ V.arrow.hom.hom = _
      rw [Category.assoc, hy]
      simp
    let : Mono i := inferInstanceAs (Mono ((Grp.forget (Over Base)).map V.arrow))
    let : IsMonHom v :=
      { one_hom := by
          apply (cancel_mono i).mp
          rw [Category.assoc, hv, IsMonHom.one_hom, IsMonHom.one_hom]
        mul_hom := by
          apply (cancel_mono i).mp
          rw [Category.assoc, hv, IsMonHom.mul_hom, Category.assoc, IsMonHom.mul_hom,
            MonoidalCategory.tensorHom_comp_tensorHom_assoc, hv] }
    exact Subobject.le_of_comm (Grp.homMk v) (Grp.hom_ext _ _ hv)
  exact le_antisymm (hle S.levi C S.levi_closed (fun B _ _ x ↦ (hp B x).mp))
    (hle C S.levi (isClosedSubgroupScheme_algebraicRealPointCentralizer G z) (fun B _ _ x ↦ (hp B x).mpr))

/-- The real points of the smooth parabolic scheme are the prescribed
matrix flag stabilizer. -/
def SplitFlagSmoothScheme.parabolicRealEquiv :
    (pt ⟶ (S.parabolic : Grp (Over Base)).X) ≃* symplecticSplitFlagParabolic c :=
  schemeRealPointEquiv S.parabolic _ S.parabolic_points

/-- The real points of the smooth Levi scheme are the prescribed
matrix stabilizer of the signed eigenspaces. -/
def SplitFlagSmoothScheme.leviRealEquiv :
    (pt ⟶ (S.levi : Grp (Over Base)).X) ≃*
      ↥(symplecticSplitFlagParabolic c ⊓ symplecticSplitFlagParabolic (-c)) :=
  schemeRealPointEquiv S.levi _ S.levi_points

/-- The two real-point identifications carry the algebraic retraction to
the actual matrix Levi retraction. -/
theorem SplitFlagSmoothScheme.retraction_real_apply (x : pt ⟶ (S.parabolic : Grp (Over Base)).X) :
    S.leviRealEquiv (realGroupHom S.retraction x) = splitFlagLeviRetraction c (S.parabolicRealEquiv x) := by
  apply Subtype.ext
  apply Subtype.ext
  ext i k
  change ((E) ((x ≫ S.retraction.hom.hom) ≫ S.levi.arrow.hom.hom)).val i k = _
  rw [Category.assoc, ← Grp.comp_hom_hom, S.retraction_entries ℝ, splitFlagLeviRetraction_apply]
  rfl

end ClassicalFPP.SectionFour
