import ClassicalFPP.SectionFiveMinusculeWeights
import ClassicalFPP.SectionFourOriginalFullRootSet
import ClassicalFPP.ProductCompactRoots
import ClassicalFPP.SectionFourSymplecticCoroots

/-! Coordinate support of roots of the complex symplectic diagonal Cartan. -/

noncomputable section

open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "h" => minusculeCartan (I := I)
local notation "g" => LieAlgebra.Symplectic.sp I ℂ

/-- The dual basis of the standard symplectic diagonal Cartan. -/
def minusculeFullWeightBasis : Module.Basis I ℂ (Module.Dual ℂ h) :=
  ((Pi.basisFun ℂ I).map minusculeCartanEquiv.symm).dualBasis

theorem minusculeFullWeightBasis_eval (i : I) (H : h) :
    minusculeFullWeightBasis i H = minusculeCartanCoordinate i H := by
  rw [minusculeFullWeightBasis, Module.Basis.dualBasis_apply,
    Module.Basis.map_repr]
  change (Pi.basisFun ℂ I).repr (minusculeCartanEquiv H) i = _
  simp only [Pi.basisFun_repr]
  rfl

theorem minusculeSignedWeight_eq_signedBasis (s : I ⊕ I) :
    minusculeSignedWeight s =
      SectionFour.signedCoordinateVector minusculeFullWeightBasis s := by
  cases s <;> ext H <;>
    simp [minusculeSignedWeight, SectionFour.signedCoordinateVector,
      minusculeFullWeightBasis_eval]

/-- The difference of two signed defining weights. -/
def minusculeRootFunctional (s t : I ⊕ I) : Module.Dual ℂ h :=
  minusculeSignedWeight s - minusculeSignedWeight t

theorem minusculeRootFunctional_apply (s t : I ⊕ I) (H : h) :
    minusculeRootFunctional s t H =
      SectionFour.nativeSignedDiagonal (fun i ↦ H.val.val (.inl i) (.inl i)) s -
        SectionFour.nativeSignedDiagonal (fun i ↦ H.val.val (.inl i) (.inl i)) t := by
  cases s <;> cases t <;>
    simp [minusculeRootFunctional, minusculeSignedWeight,
      SectionFour.nativeSignedDiagonal, minusculeCartanCoordinate_apply]

theorem minusculeRootFunctional_ne_zero (s t : I ⊕ I) (hst : s ≠ t) :
    minusculeRootFunctional s t ≠ 0 := by
  intro hz
  apply hst
  apply SectionFour.signed_coordinate_functions_injective (I := I)
  funext a
  have heval := LinearMap.congr_fun hz (minusculeCartanEquiv.symm a)
  rw [minusculeRootFunctional_apply] at heval
  have hc : (fun i ↦ (minusculeCartanEquiv.symm a).val.val (.inl i) (.inl i)) = a := by
    change minusculeCartanEquiv (minusculeCartanEquiv.symm a) = a
    exact minusculeCartanEquiv.apply_symm_apply a
  rw [hc] at heval
  exact sub_eq_zero.mp heval

/-- Every root of the complex symplectic diagonal Cartan is a difference
of two distinct signed diagonal coordinate weights. -/
theorem minuscule_root_signed_coordinates (α : (h).root) :
    ∃ s t : I ⊕ I, s ≠ t ∧
      ∀ H : h, α.1 H =
        SectionFour.nativeSignedDiagonal
            (fun i ↦ H.val.val (.inl i) (.inl i)) s -
          SectionFour.nativeSignedDiagonal
            (fun i ↦ H.val.val (.inl i) (.inl i)) t := by
  obtain ⟨X, hX, hXne⟩ := α.1.exists_ne_zero
  have hentry : ∃ s t : I ⊕ I, X.val s t ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hXne
    apply Subtype.ext
    ext s t
    exact hn s t
  obtain ⟨s, t, hst⟩ := hentry
  have hcoord (H : h) : α.1 H =
      SectionFour.nativeSignedDiagonal
          (fun i ↦ H.val.val (.inl i) (.inl i)) s -
        SectionFour.nativeSignedDiagonal
          (fun i ↦ H.val.val (.inl i) (.inl i)) t := by
    have heq := IsKilling.lie_eq_smul_of_mem_rootSpace hX H
    have hm := congrArg (fun Y : g ↦ Y.val s t) heq
    have hH := congrArg Subtype.val (minusculeCartan_eq_levi H)
    change ((H.val.val * X.val - X.val * H.val.val) s t) =
      α.1 H * X.val s t at hm
    rw [hH, SectionFour.symplecticLevi_diagonal_matrix, Matrix.sub_apply,
      Matrix.diagonal_mul, Matrix.mul_diagonal] at hm
    have hf :
        (SectionFour.nativeSignedDiagonal
              (fun i ↦ H.val.val (.inl i) (.inl i)) s -
            SectionFour.nativeSignedDiagonal
              (fun i ↦ H.val.val (.inl i) (.inl i)) t) * X.val s t =
          α.1 H * X.val s t := by
      calc
        _ = SectionFour.nativeSignedDiagonal
              (fun i ↦ H.val.val (.inl i) (.inl i)) s * X.val s t -
            X.val s t * SectionFour.nativeSignedDiagonal
              (fun i ↦ H.val.val (.inl i) (.inl i)) t := by ring
        _ = _ := hm
    have hs := mul_right_cancel₀ hst hf
    exact hs.symm
  refine ⟨s, t, ?_, hcoord⟩
  intro he
  subst t
  apply root_linear_ne_zero h α
  apply LinearMap.ext
  intro H
  exact (hcoord H).trans (sub_self _)

theorem minuscule_root_mem_signed_coordinates (α : (h).root) :
    ∃ s t : I ⊕ I, s ≠ t ∧
      α.1.toLinear = minusculeRootFunctional s t := by
  obtain ⟨s, t, hst, hα⟩ := minuscule_root_signed_coordinates α
  refine ⟨s, t, hst, ?_⟩
  ext H
  exact (hα H).trans (minusculeRootFunctional_apply s t H).symm

/-- Every nonzero signed coordinate difference is an actual root. -/
theorem exists_minuscule_root_of_pair (s t : I ⊕ I) (hst : s ≠ t) :
    ∃ α : (h).root, α.1.toLinear = minusculeRootFunctional s t := by
  let V : LieAlgebra.Symplectic.sp I ℝ :=
    ⟨symplecticMatrixRootVector s t, symplecticMatrixRootVector_mem s t⟩
  let X : g := SectionFour.symplecticRealInclusion V
  let χ := minusculeRootFunctional s t
  have hXval (u v : I ⊕ I) :
      X.val u v = (symplecticMatrixRootVector s t u v : ℂ) := rfl
  have hX : X ∈ rootSpace h (χ : h → ℂ) := by
    apply weightSpace_le_genWeightSpace g χ
    apply (mem_weightSpace _ _).mpr
    intro H
    apply Subtype.ext
    ext u v
    have heq := congrArg Subtype.val (minusculeCartan_eq_levi H)
    change (H.val.val * X.val - X.val * H.val.val) u v = χ H * X.val u v
    rw [heq, SectionFour.symplecticLevi_diagonal_matrix,
      Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      minusculeRootFunctional_apply]
    by_cases huv : symplecticMatrixRootVector s t u v = 0
    · simp [hXval, huv]
    · have hc := SectionFour.complex_root_matrix_support s t u v huv
        (fun i ↦ H.val.val (.inl i) (.inl i))
      rw [hXval]
      calc
        _ = (SectionFour.nativeSignedDiagonal
              (fun i ↦ H.val.val (.inl i) (.inl i)) u -
            SectionFour.nativeSignedDiagonal
              (fun i ↦ H.val.val (.inl i) (.inl i)) v) *
              (symplecticMatrixRootVector s t u v : ℂ) := by ring
        _ = _ := congrArg (· * (symplecticMatrixRootVector s t u v : ℂ)) hc
  have hXne : X ≠ 0 := by
    intro hz
    have he := congrArg (fun Y : g ↦ Y.val s t) hz
    rw [hXval, symplecticMatrixRootVector_apply] at he
    norm_num at he
  have hspace : rootSpace h (χ : h → ℂ) ≠ ⊥ := by
    intro hz
    exact hXne (by simpa only [hz, LieSubmodule.mem_bot] using hX)
  exact ⟨rootOfLinear h χ hspace (minusculeRootFunctional_ne_zero s t hst), rfl⟩

/-- The actual complex symplectic roots are exactly the type-C roots in
the dual basis of the diagonal Cartan. -/
theorem minuscule_rootSystem_range :
    Set.range (IsKilling.rootSystem h).root =
      SectionFour.symplecticCoordinateRoots (minusculeFullWeightBasis (I := I)) := by
  ext ν
  constructor
  · rintro ⟨α, rfl⟩
    obtain ⟨s, t, hst, hα⟩ := minuscule_root_mem_signed_coordinates α
    refine ⟨s, t, hst, ?_⟩
    rw [← minusculeSignedWeight_eq_signedBasis s,
      ← minusculeSignedWeight_eq_signedBasis t]
    exact hα
  · rintro ⟨s, t, hst, rfl⟩
    obtain ⟨α, hα⟩ := exists_minuscule_root_of_pair s t hst
    refine ⟨α, ?_⟩
    rw [← minusculeSignedWeight_eq_signedBasis s,
      ← minusculeSignedWeight_eq_signedBasis t]
    exact hα

end ClassicalFPP.SectionFive
