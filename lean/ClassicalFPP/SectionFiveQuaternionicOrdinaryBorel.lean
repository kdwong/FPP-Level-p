import ClassicalFPP.SectionFiveQuaternionicOrdinaryChamberRefinement
import ClassicalFPP.SectionFiveQuaternionicOrdinaryParabolic

/-! The prescribed full Cartan and positive Borel lie in the original ordinary parabolic. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable (s m : ℕ)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "G" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "A" => Fin m ⊕ (Fin s ⊕ Fin s)
local notation "E" => (quaternionicSymplecticComplexification ε
  (signaturePlaneSign_square _ _)).trans (quaternionicOrdinaryCanonicalLieEquiv s m)
local notation "h" => quaternionicOrdinaryFullCartan s m
local notation "d" => quaternionicResidualRegularParameters s
local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d
local notation "p" => quaternionicResidualOrdinaryParabolic s m d

private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ G := isKilling_complexification

/-- The full Cartan coordinates are the prescribed original Cartan
equivalence followed by the existing diagonal coordinate equivalence. -/
def quaternionicOrdinaryCartanCoordinates : h ≃ₗ[ℂ] (A → ℂ) :=
  (quaternionicOrdinaryFullCartanEquiv s m).toLinearEquiv.trans minusculeCartanEquiv

/-- Every original Cartan element has exactly its signed defining diagonal. -/
theorem quaternionicOrdinaryCartan_matrix (X : h) :
    ((E) X.val).val =
      Matrix.diagonal (nativeSignedDiagonal (quaternionicOrdinaryCartanCoordinates s m X)) := by
  let Y := quaternionicOrdinaryFullCartanEquiv s m X
  have he := congrArg Subtype.val (minusculeCartan_eq_levi Y)
  exact he.trans (symplecticLevi_diagonal_matrix _)

theorem quaternionicOrdinaryCartanCoordinates_parameter (a : A → ℝ) :
    quaternionicOrdinaryCartanCoordinates s m (quaternionicOrdinaryFullCartanParameter s m a) =
      fun i ↦ (a i : ℂ) := by
  simp only [quaternionicOrdinaryCartanCoordinates, quaternionicOrdinaryFullCartanParameter,
    LinearEquiv.trans_apply, LieEquiv.coe_toLinearEquiv, LieEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

theorem quaternionicOrdinaryCartanParameter_matrix (a : A → ℝ) :
    ((E) (quaternionicOrdinaryFullCartanParameter s m a).val).val =
      Matrix.diagonal (fun u ↦
        (OrdinaryInduction.splitDiagonalWeights (R := ℝ) a u : ℂ)) := by
  rw [quaternionicOrdinaryCartan_matrix, quaternionicOrdinaryCartanCoordinates_parameter]
  congr 1
  funext u
  cases u <;> simp [nativeSignedDiagonal, OrdinaryInduction.splitDiagonalWeights]

/-- The original ordinary split element has its prescribed coarse signed diagonal. -/
theorem quaternionicOrdinarySplitElement_matrix :
    ((E) H).val = Matrix.diagonal (fun u ↦
      (quaternionicOrdinaryCanonicalSplitEigenvalues s m d u : ℂ)) := by
  have he : (quaternionicSymplecticComplexification ε
      (signaturePlaneSign_square _ _)) H = (quaternionicResidualSplitElement s m d).val := by
    change quaternionicSymplecticComplexificationMap ε H = _
    rw [quaternionicSymplecticComplexificationMap_tmul, one_smul]
  change (quaternionicOrdinaryCanonicalLieEquiv s m
    ((quaternionicSymplecticComplexification ε (signaturePlaneSign_square _ _)) H)).val = _
  rw [he]
  exact quaternionicOrdinaryCanonicalLieEquiv_split s m d

/-- The original split element belongs to the prescribed full Cartan. -/
def quaternionicOrdinarySplitCartanElement : h :=
  ⟨H, by
    change (E) H ∈ minusculeCartan
    apply (minusculeCartan_mem_iff _).mpr
    rw [quaternionicOrdinarySplitElement_matrix]
    exact Matrix.isDiag_diagonal _⟩

/-- The full Cartan lies in the original ordinary parabolic. -/
theorem quaternionicOrdinaryFullCartan_le_parabolic : h ≤ p := by
  intro X hX
  change X ∈ nonnegativeAdjointSubalgebra H
  apply Submodule.mem_iSup_of_mem ⟨0, le_rfl⟩
  apply Module.End.mem_eigenspace_iff.mpr
  change ⁅H, X⁆ = (0 : ℂ) • X
  rw [zero_smul]
  exact congrArg Subtype.val
    (LieModule.IsTrivial.trivial (quaternionicOrdinarySplitCartanElement s m) (⟨X, hX⟩ : h))

private theorem root_evaluation_at_entry (μ : Module.Dual ℂ h) (X : G)
    (hX : X ∈ rootSpace h (μ : h → ℂ)) (K : h) (a : A ⊕ A → ℂ)
    (hK : ((E) K.val).val = Matrix.diagonal a) (u v : A ⊕ A)
    (hne : ((E) X).val u v ≠ 0) : μ K = a u - a v := by
  have he := congrArg (fun Y : G ↦ (E) Y) (IsKilling.lie_eq_smul_of_mem_rootSpace hX K)
  have he' : ⁅(E) K.val, (E) X⁆ = μ K • (E) X :=
    ((E).map_lie _ _).symm.trans (he.trans ((E).map_smul _ _))
  have hm := congrArg (fun Y : LieAlgebra.Symplectic.sp A ℂ ↦ Y.val u v) he'
  change (((E) K.val).val * ((E) X).val - ((E) X).val * ((E) K.val).val) u v =
    μ K * ((E) X).val u v at hm
  rw [hK, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at hm
  apply (mul_right_cancel₀ hne)
  calc
    μ K * ((E) X).val u v = _ := hm.symm
    _ = (a u - a v) * ((E) X).val u v := by ring

private theorem positive_root_mem_parabolic (μ : Module.Dual ℂ h)
    (hμ : 0 < (μ (quaternionicOrdinaryFullCartanParameter s m
      (quaternionicOrdinaryChamberCoordinates s m))).re)
    (X : G) (hX : X ∈ rootSpace h (μ : h → ℂ)) : X ∈ p := by
  by_cases hz : X = 0
  · subst X
    exact (p).zero_mem
  have hentry : ∃ u v : A ⊕ A, ((E) X).val u v ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hz
    apply (E).injective
    exact (Subtype.ext (Matrix.ext hn)).trans (map_zero (E)).symm
  obtain ⟨u, v, huv⟩ := hentry
  let T := quaternionicOrdinaryFullCartanParameter s m (quaternionicOrdinaryChamberCoordinates s m)
  let K := quaternionicOrdinarySplitCartanElement s m
  have hT := root_evaluation_at_entry s m μ X hX T _
    (quaternionicOrdinaryCartanParameter_matrix s m _) u v huv
  have hK := root_evaluation_at_entry s m μ X hX K _
    (quaternionicOrdinarySplitElement_matrix s m) u v huv
  have hf : 0 < OrdinaryInduction.splitDiagonalWeights (R := ℝ)
      (quaternionicOrdinaryChamberCoordinates s m) u -
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
        (quaternionicOrdinaryChamberCoordinates s m) v := by
    rw [hT, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re] at hμ
    exact hμ
  have hr := quaternionicOrdinaryChamber_refines_split s m u v hf
  change X ∈ nonnegativeAdjointSubalgebra H
  apply Submodule.mem_iSup_of_mem
    ⟨quaternionicOrdinaryCanonicalSplitEigenvalues s m d u -
      quaternionicOrdinaryCanonicalSplitEigenvalues s m d v, hr⟩
  apply Module.End.mem_eigenspace_iff.mpr
  change ⁅H, X⁆ = _
  have he := IsKilling.lie_eq_smul_of_mem_rootSpace hX K
  change ⁅H, X⁆ = μ K • X at he
  exact he.trans (congrArg (fun c : ℂ ↦ c • X) (hK.trans (Complex.ofReal_sub _ _).symm))

/-- The positive nilpotent subalgebra of the prescribed full Cartan is
contained in the original ordinary parabolic, with no compatibility hypothesis. -/
theorem quaternionicOrdinaryPositiveBorel_le_parabolic :
    positiveRootSubalgebra (quaternionicResidualOrdinaryPositiveCartan s m).h
      (quaternionicResidualOrdinaryPositiveCartan s m).positiveElement ≤ p := by
  change (positiveRootSubalgebra h (quaternionicOrdinaryFullCartanParameter s m
    (quaternionicOrdinaryChamberCoordinates s m))).toSubmodule ≤ (p).toSubmodule
  simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
  exact iSup_le fun μ ↦ iSup_le fun hμ ↦ fun X hX ↦ positive_root_mem_parabolic s m μ hμ X hX

end ClassicalFPP.SectionFive
