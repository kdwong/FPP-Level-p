import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.ScalarLine
import AlgebraicFPP.Symplectic.SplitPair
import AlgebraicFPP.HCForms
import ClassicalFPP.SectionFourOriginalCompactTypes
import ClassicalFPP.SectionFourLemma47DeterminantLine
import ClassicalFPP.SectionFourOriginalCompactConnected
import ClassicalFPP.SectionFourOriginalCompactRealConjugation

/-! The scalar holomorphic module used at the end of the split symplectic argument. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open ClassicalFPP.RationalComodule
open scoped TensorProduct Matrix

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2100000
set_option maxRecDepth 4800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing
private local instance (m : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin m) ℝ) := isKilling_sp
private local instance (m : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin m) ℝ) := isKilling_complexification

/-- The scalar holomorphic discrete-series coefficient, including the
trivial representation in rank zero. -/
structure ScalarHolomorphicSeries (m : ℕ) where
  H : HC.{0} (splitSymplecticPresentation m).pair
  simple : (ABPTV.inCoordinates (splitSymplecticPresentation m) H).IsIrreducible
  positive : ABPTV.IsUnitarizable (splitSymplecticPresentation m) H
  v : H.obj.V
  ne : v ≠ 0
  scalar : ∀ X : Matrix (Fin m) (Fin m) ℂ,
    originalCompactMatrixAction m (ABPTV.inCoordinates (splitSymplecticPresentation m) H).coaction X v = (((m + 1 : ℕ) : ℂ) * X.trace) • v
  lower : ∀ X : symmetricMatrices (Fin m), H.obj.lieAction
    ((originalNativeSymplecticMatrixCoordinates m).lie.symm (symplecticLower X)) v = 0

section
variable (m : ℕ)
local notation "Q" => originalSymplecticCartanPair m
local notation "A" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra m
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra m)
local notation "spR" => LieAlgebra.Symplectic.sp (Fin m) ℝ
local notation "L" => (originalNativeSymplecticMatrixCoordinates m).lie
local notation "E" => originalCompactTangentEquiv m
local notation "F" => originalNativeCompactLieEquiv m

private theorem native_real_oscillator (x : spR) :
    Oscillator.IsReal ((L) (1 ⊗ₜ[ℝ] x)) := by
  refine Oscillator.native_real _ (symplecticRealInclusion x).val
    (symplecticCayleyInverse (Fin m)) (symplecticCayleyMatrix (Fin m))
    (fun _ _ ↦ Complex.conj_ofReal _) rfl rfl ?_
  change (symplecticPhaseLieEquiv
    (symplecticCartanLieCoordinates symplecticComplexification (1 ⊗ₜ[ℝ] x))).val = _
  rw [symplecticPhaseLieEquiv_apply, symplecticCartanLieCoordinates_apply,
    symplecticCayley_apply, symplecticComplexification_tmul, one_smul]

/-- There is a unitarizable simple algebraic Harish–Chandra module with
lowest compact character det raised to the power m+1 and with a lowest
vector killed by the lower symmetric block. -/
theorem scalar_holomorphic_exists : Nonempty (ScalarHolomorphicSeries m) := by
  let M := fun d : 𝔨 ↦ (F) ((E).symm d)
  let e := (E) ((F).symm 1)
  have he : M e = 1 := by
    dsimp only [M,e]
    rw [LieEquiv.symm_apply_apply, LieEquiv.apply_symm_apply]
  have hl (d : 𝔨) : ((L) ((Q).inclusion d)).val =
      Matrix.fromBlocks (M d) 0 0 (-(M d)ᵀ) := by
    have h := originalCompactTangentEquiv_inclusion m ((E).symm d)
    rw [LieEquiv.apply_symm_apply] at h
    rw [h]
    exact congrArg Subtype.val (originalNativeCompactLieEquiv_coordinates m ((E).symm d))
  let χ := (centralNativeDeterminant m) ^ (m+1)
  have hχ (d : 𝔨) : tangentFunctional (A) d (χ : A) =
      ((m+1 : ℕ) : ℂ) * (M d).trace := by
    change tangentFunctional (A) d (((centralNativeDeterminant m) : A) ^ (m+1)) = _
    rw [tangentFunctional_groupLike_pow (centralNativeDeterminant m)]
    exact congrArg (fun z : ℂ ↦ ((m+1 : ℕ) : ℂ) * z) (nativeDeterminant_tangent m d)
  obtain ⟨X,hs,hu,v,hv,ht,hb⟩ := Oscillator.scalar_line (m := m) (Q)
    (R := splitSymplecticPresentation m) (compactCoordinateAlgebraicPointsSeparate m)
    (compactOriginalCoordinate_connected m) (originalSymplecticPairConjugation m).inclusion
    (L).toLieHom M (native_real_oscillator m) hl e he χ hχ
  refine ⟨⟨X,hs,hu,v,hv,?_,?_⟩⟩
  · intro Z
    let Y := ABPTV.inCoordinates (splitSymplecticPresentation m) X
    let d := (E) ((F).symm Z)
    have hd : M d = Z := by
      dsimp only [M,d]
      rw [LieEquiv.symm_apply_apply, LieEquiv.apply_symm_apply]
    have hg := ht d
    rw [hd] at hg
    exact (LinearMap.congr_fun (Representations.differential (P := (Q).pairCoordinates) Y d) v).symm.trans hg
  · intro Z
    apply hb _ Z.val
    change ((L) ((L).symm (symplecticLower Z))).val = _
    exact congrArg Subtype.val ((L).apply_symm_apply (symplecticLower Z))

end

end ClassicalFPP.SectionFour
