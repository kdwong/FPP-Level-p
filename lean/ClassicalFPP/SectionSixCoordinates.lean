import ClassicalFPP.SectionSixPositiveRoots
import ClassicalFPP.SectionSixShift
import TauCeti.LinearAlgebra.Eigenspace.BaseChange

/-! Construction of the noncompact-radical coordinate equivalence from
an orthogonal Lie equivalence preserving the Cartan involution and grading. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

theorem eigenspace_sum_map {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (F : V ≃ₗ[ℂ] W)
    (A : Module.End ℂ V) (B : Module.End ℂ W)
    (h : ∀ X, F (A X) = B (F X)) (S : Set ℂ) :
    (⨆ z ∈ S, A.eigenspace z).map F.toLinearMap = ⨆ z ∈ S, B.eigenspace z := by
  have he (z : ℂ) : (A.eigenspace z).map F.toLinearMap = B.eigenspace z := by
    ext Y
    constructor
    · rintro ⟨X, hX, rfl⟩
      apply Module.End.mem_eigenspace_iff.mpr
      change B (F X) = z • F X
      rw [← h, Module.End.mem_eigenspace_iff.mp hX, map_smul]
    · intro hY
      refine ⟨F.symm Y, Module.End.mem_eigenspace_iff.mpr ?_, F.apply_symm_apply Y⟩
      apply F.injective
      rw [h, map_smul, F.apply_symm_apply, Module.End.mem_eigenspace_iff.mp hY]
  simp_rw [Submodule.map_iSup, he]

theorem eigenspace_sum_mem_iff {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (F : V ≃ₗ[ℂ] W)
    (A : Module.End ℂ V) (B : Module.End ℂ W)
    (h : ∀ X, F (A X) = B (F X)) (S : Set ℂ) (X : V) :
    X ∈ (⨆ z ∈ S, A.eigenspace z) ↔ F X ∈ (⨆ z ∈ S, B.eigenspace z) := by
  rw [← eigenspace_sum_map F A B h S]
  constructor
  · intro hX
    exact ⟨X, hX, rfl⟩
  · rintro ⟨Y, hY, he⟩
    have hYX := F.injective he
    rwa [hYX] at hY

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  {J : Type*} [Fintype J] [DecidableEq J]

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "L[" opp "]" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp)
local notation "V" => Q.noncompactRadicalSubspace

theorem cartan_noncompact_iff_complexTheta_neg (X : 𝔤) :
    X ∈ P.p ↔ complexificationLieEquiv P.theta X = -X := by
  change X ∈ (Module.End.eigenspace P.theta.toLinearMap (-1)).baseChange ℂ ↔ _
  rw [← Module.End.eigenspace_baseChange_of_flat]
  rw [Module.End.mem_eigenspace_iff]
  simp only [map_neg, map_one, neg_one_smul]
  rfl

variable (opp : J → J) (ho : Function.Involutive opp)
  (a : J → ℝ) (ha : ∀ i, a (opp i) = -a i) (c : J → Bool)
variable (F : (ℂ ⊗[ℝ] g₀) ≃ₗ⁅ℂ⁆
    (skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp)))
variable
  (hgrading : (F (Q.grading : ℂ ⊗[ℝ] g₀)).val = Matrix.diagonal (fun i ↦ (a i : ℂ)))
  (hθ : ∀ X : ℂ ⊗[ℝ] g₀,
    (F (complexificationLieEquiv P.theta X)).val = matrixTheta c (F X).val)

include hgrading in
theorem orthogonal_coordinates_radical (X : 𝔤) :
    X ∈ Q.u ↔ F X ∈ orthogonalPositivePart opp ho a ha := by
  have hG : F (Q.grading : 𝔤) =
      orthogonalPairingDiagonal opp ho (fun i ↦ (a i : ℂ)) (by
        intro i
        rw [ha, Complex.ofReal_neg]) := Subtype.ext hgrading
  have hcomm (X : 𝔤) : F (Q.gradingAction X) = orthogonalGradingAction opp ho a ha (F X) := by
    change F ⁅(Q.grading : 𝔤), X⁆ = orthogonalGradingAction opp ho a ha (F X)
    rw [F.map_lie, hG]
    rfl
  change X ∈ Q.u.toSubmodule ↔ _
  rw [Q.radical_eq_gradingPart]
  exact eigenspace_sum_mem_iff F.toLinearEquiv _ _ hcomm {z | 0 < z.re} X

include hθ in
theorem orthogonal_coordinates_noncompact (X : 𝔤) :
    X ∈ P.p ↔ matrixTheta c (F X).val = -(F X).val := by
  rw [cartan_noncompact_iff_complexTheta_neg]
  constructor
  · intro hX
    rw [← hθ, hX, map_neg]
    rfl
  · intro hX
    apply F.injective
    apply Subtype.ext
    change (F (complexificationLieEquiv P.theta X)).val = (F (-X)).val
    rw [hθ, map_neg]
    exact hX

include ho ha hgrading hθ

theorem orthogonal_coordinates_noncompact_radical (X : 𝔤) :
    X ∈ Q.u ∧ X ∈ P.p ↔ (F X).val ∈ positiveNoncompactMatrices opp a c := by
  rw [orthogonal_coordinates_radical Q opp ho a ha F hgrading,
    orthogonal_coordinates_noncompact opp c F hθ,
    mem_orthogonalPositivePart_iff opp ho a ha,
    mem_positiveNoncompactMatrices_iff opp ho]
  exact (and_iff_right (F X).property).symm

def orthogonalNilradicalCoordinateMap : V →ₗ[ℂ] positiveNoncompactMatrices opp a c where
  toFun M := ⟨(F (M.val : 𝔤)).val,
    (orthogonal_coordinates_noncompact_radical Q opp ho a ha c F hgrading hθ _).mp
      ⟨M.val.property, M.property⟩⟩
  map_add' M N := by
    apply Subtype.ext
    change (F ((M.val : 𝔤) + (N.val : 𝔤))).val = _
    rw [map_add]
    rfl
  map_smul' z M := by
    apply Subtype.ext
    change (F (z • (M.val : 𝔤))).val = _
    rw [map_smul]
    rfl

theorem orthogonalNilradicalCoordinateMap_bijective : Function.Bijective
    (orthogonalNilradicalCoordinateMap Q opp ho a ha c F hgrading hθ) := by
  constructor
  · intro M N h
    apply Subtype.ext
    apply Subtype.ext
    apply F.injective
    apply Subtype.ext
    change (F (M.val : 𝔤)).val = (F (N.val : 𝔤)).val
    exact congrArg (fun Z : positiveNoncompactMatrices opp a c ↦ Z.val) h
  · intro N
    let Y : L[opp] := ⟨N.val,
      ((mem_positiveNoncompactMatrices_iff opp ho a c N.val).mp N.property).1⟩
    let X := F.symm Y
    have hX : X ∈ Q.u ∧ X ∈ P.p :=
      (orthogonal_coordinates_noncompact_radical Q opp ho a ha c F hgrading hθ X).mpr (by
        change (F (F.symm Y)).val ∈ positiveNoncompactMatrices opp a c
        simpa only [F.apply_symm_apply] using N.property)
    refine ⟨⟨⟨X, hX.1⟩, hX.2⟩, ?_⟩
    apply Subtype.ext
    change (F (F.symm Y)).val = Y.val
    exact congrArg (fun Z : L[opp] ↦ Z.val) (F.apply_symm_apply Y)

/-- The actual noncompact-radical coordinates are constructed from the
ambient Lie equivalence and its compatibility with the involution and grading. -/
def orthogonalNilradicalCoordinateEquiv : V ≃ₗ[ℂ] positiveNoncompactMatrices opp a c :=
  LinearEquiv.ofBijective (orthogonalNilradicalCoordinateMap Q opp ho a ha c F hgrading hθ)
    (orthogonalNilradicalCoordinateMap_bijective Q opp ho a ha c F hgrading hθ)

theorem orthogonalNilradicalCoordinateEquiv_val (M : V) :
    (orthogonalNilradicalCoordinateEquiv Q opp ho a ha c F hgrading hθ M).val =
      (F (M.val : 𝔤)).val := rfl

variable {D : CompactWeightData P} (C : BottomLayerCartan D Q)

theorem orthogonal_bottomLayer_shift_zero (hc : ∀ i, c (opp i) = c i)
    (T : D.h) (d : J → ℂ) (hd : ∀ i, d (opp i) = -d i)
    (hsupport : ∀ i, a i ≠ 0 → d i = 0)
    (hT : (F ((T : P.k) : 𝔤)).val = Matrix.diagonal d) :
    C.noncompactShift T = 0 := by
  let E := orthogonalNilradicalCoordinateEquiv Q opp ho a ha c F hgrading hθ
  let f := (L[opp]).incl.comp F.toLieHom
  exact bottomLayer_residual_shift_zero Q C opp ho a ha c hc f E
    (fun _ ↦ rfl) T d hd hsupport hT

end ClassicalFPP.SectionSix
