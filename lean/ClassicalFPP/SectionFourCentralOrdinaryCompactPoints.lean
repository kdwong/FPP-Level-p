import ClassicalFPP.SectionFourCentralOrdinaryCompactEvaluation
import ClassicalFPP.SectionFourCompactLeviPoints

/-! Points of the full rational compact stabilizer of the central split element. -/

noncomputable section

open Matrix WithConv Langlands.ClassicalAndExceptionalGroups TauCeti.GeneralLinear

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)
  (S : Type) [CommRing S] [Algebra ℝ S]

local notation "O" => centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "Idx" => Fin n ⊕ Fin n
local notation "F" => toSymplecticBlocks n S
  ((centralOriginalOrdinarySplitForm s hs).map (algebraMap ℝ S))

def centralOriginalOrdinaryCompactPointMatrix (p : O →ₐ[ℝ] S) :
    Matrix Idx Idx S :=
  (centralOriginalOrdinaryGenericMatrix s hs).map p

theorem centralOriginalOrdinaryCompactPointMatrix_symplectic (p : O →ₐ[ℝ] S) :
    centralOriginalOrdinaryCompactPointMatrix s hs S p ∈
      Matrix.symplecticGroup (Fin n) S :=
  SymplecticGroup.map_mem
    (SymplecticGroup.mem_iff'.mpr
      (centralOriginalOrdinaryGenericMatrix_symplectic s hs)) p

theorem centralOriginalOrdinaryCompactPointMatrix_orthogonal (p : O →ₐ[ℝ] S) :
    (centralOriginalOrdinaryCompactPointMatrix s hs S p).transpose *
      centralOriginalOrdinaryCompactPointMatrix s hs S p = 1 := by
  have h := congrArg (fun A : Matrix Idx Idx O ↦ A.map p)
    (centralOriginalOrdinaryGenericMatrix_orthogonal s hs)
  have h1 : (1 : Matrix Idx Idx O).map p = 1 :=
    Matrix.map_one _ (map_zero p) (map_one p)
  rw [Matrix.map_mul, Matrix.transpose_map, h1] at h
  exact h

theorem centralOriginalOrdinaryCompactPointMatrix_commute_split (p : O →ₐ[ℝ] S) :
    Commute (centralOriginalOrdinaryCompactPointMatrix s hs S p)
      ((centralRegularRealSplit s hs).val.map (algebraMap ℝ S)) := by
  have hF : ((centralRegularRealSplit s hs).val.map (algebraMap ℝ O)).map p =
      (centralRegularRealSplit s hs).val.map (algebraMap ℝ S) := by
    ext i j
    exact p.commutes _
  have h := congrArg (fun A : Matrix Idx Idx O ↦ A.map p)
    (centralOriginalOrdinaryGenericMatrix_commute_split s hs).eq
  rw [Matrix.map_mul, Matrix.map_mul, hF] at h
  exact h

theorem centralOriginalOrdinaryCompactPointMatrix_preserves_split (p : O →ₐ[ℝ] S) :
    centralOriginalOrdinaryCompactPointMatrix s hs S p * F *
      (centralOriginalOrdinaryCompactPointMatrix s hs S p).transpose = F := by
  have hF : F = (centralRegularRealSplit s hs).val.map (algebraMap ℝ S) := by
    change toSymplecticBlocks n S
      (((toSymplecticBlocks n ℝ).symm (centralRegularRealSplit s hs).val).map
        (algebraMap ℝ S)) = _
    rw [← toSymplecticBlocks_map]
    exact congrArg (fun X : Matrix Idx Idx ℝ ↦ X.map (algebraMap ℝ S))
      ((toSymplecticBlocks n ℝ).apply_symm_apply (centralRegularRealSplit s hs).val)
  rw [hF]
  exact (orthogonal_preserves_form_iff_commute _ _
    (centralOriginalOrdinaryCompactPointMatrix_orthogonal s hs S p)).mpr
      (centralOriginalOrdinaryCompactPointMatrix_commute_split s hs S p)

theorem centralOriginalOrdinaryCompactCoordinate_ext {p q : O →ₐ[ℝ] S}
    (h : centralOriginalOrdinaryCompactPointMatrix s hs S p =
      centralOriginalOrdinaryCompactPointMatrix s hs S q) : p = q := by
  let k := (centralOriginalOrdinaryCompactQuotient s hs).hom.toAlgHom
  change (toSymplecticBlocks n O
      ((genericMatrix ℝ (n + n)).map k)).map p =
    (toSymplecticBlocks n O
      ((genericMatrix ℝ (n + n)).map k)).map q at h
  rw [toSymplecticBlocks_map, toSymplecticBlocks_map] at h
  have hfull := (toSymplecticBlocks n S).injective h
  change (genericMatrix ℝ (n + n)).map (p.comp k) =
    (genericMatrix ℝ (n + n)).map (q.comp k) at hfull
  have he : p.comp k = q.comp k :=
    coordinateHopfAlgebra_algHom_ext ℝ (n + n) (by
      intro i j
      have hh := congrArg
        (fun X : Matrix (Fin (n + n)) (Fin (n + n)) S ↦ X i j) hfull
      simpa only [Matrix.map_apply, genericMatrix_apply] using hh)
  apply AlgHom.ext
  intro x
  obtain ⟨y, rfl⟩ := CommHopfAlgCat.mkQuotient_surjective
    (coordinateHopfAlgebra ℝ (n + n))
    (centralOriginalOrdinaryCompactHopfIdeal s hs) x
  exact AlgHom.congr_fun he y

/-- The original matrix realization of every point of the full compact
ordinary Levi, with no restriction to its identity component. -/
def centralOriginalOrdinaryCompactGeneralLinearPoints :
    WithConv (O →ₐ[ℝ] S) →*
      Matrix.GeneralLinearGroup (Fin (n + n)) S :=
  (pointsMulEquiv (R := ℝ) (A := S) (n + n)).toMonoidHom.comp
    (BialgHom.mapDomain (centralOriginalOrdinaryCompactQuotient s hs).hom)

theorem centralOriginalOrdinaryCompactGeneralLinearPoints_blocks
    (p : WithConv (O →ₐ[ℝ] S)) :
    toSymplecticBlocks n S
      (centralOriginalOrdinaryCompactGeneralLinearPoints s hs S p).val =
        centralOriginalOrdinaryCompactPointMatrix s hs S p.ofConv := rfl

theorem centralOriginalOrdinaryCompactGeneralLinearPoints_injective :
    Function.Injective (centralOriginalOrdinaryCompactGeneralLinearPoints s hs S) := by
  intro p q hpq
  have hm := congrArg (fun g : Matrix.GeneralLinearGroup (Fin (n + n)) S ↦
    toSymplecticBlocks n S g.val) hpq
  rw [centralOriginalOrdinaryCompactGeneralLinearPoints_blocks,
    centralOriginalOrdinaryCompactGeneralLinearPoints_blocks] at hm
  have hf : p.ofConv = q.ofConv :=
    centralOriginalOrdinaryCompactCoordinate_ext s hs S hm
  simpa only [toConv_ofConv] using congrArg toConv hf

theorem centralOriginalOrdinaryCompactGeneralLinearPoints_mem_range_iff
    (g : Matrix.GeneralLinearGroup (Fin (n + n)) S) :
    g ∈ (centralOriginalOrdinaryCompactGeneralLinearPoints s hs S).range ↔
      (toSymplecticBlocks n S g.val ∈ Matrix.symplecticGroup (Fin n) S) ∧
      (toSymplecticBlocks n S g.val).transpose * toSymplecticBlocks n S g.val = 1 ∧
      toSymplecticBlocks n S g.val * F *
        (toSymplecticBlocks n S g.val).transpose = F := by
  constructor
  · rintro ⟨p, rfl⟩
    rw [centralOriginalOrdinaryCompactGeneralLinearPoints_blocks]
    exact ⟨centralOriginalOrdinaryCompactPointMatrix_symplectic s hs S p.ofConv,
      centralOriginalOrdinaryCompactPointMatrix_orthogonal s hs S p.ofConv,
      centralOriginalOrdinaryCompactPointMatrix_preserves_split s hs S p.ofConv⟩
  · rintro ⟨hX, hO, hF⟩
    let X := toSymplecticBlocks n S g.val
    let p := centralOriginalOrdinaryCompactEval s hs X hX hO hF
    refine ⟨toConv p, ?_⟩
    apply Units.ext
    apply (toSymplecticBlocks n S).injective
    rw [centralOriginalOrdinaryCompactGeneralLinearPoints_blocks]
    exact centralOriginalOrdinaryCompactEval_matrix s hs X hX hO hF

abbrev centralOriginalOrdinaryCompactMatrixGroup :=
  (centralOriginalOrdinaryCompactGeneralLinearPoints s hs S).range

def centralOriginalOrdinaryCompactPointsEquiv :
    WithConv (O →ₐ[ℝ] S) ≃*
      centralOriginalOrdinaryCompactMatrixGroup s hs S :=
  MonoidHom.ofInjective
    (centralOriginalOrdinaryCompactGeneralLinearPoints_injective s hs S)

end ClassicalFPP.SectionFour
