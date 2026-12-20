import ClassicalFPP.SectionFourCompactTangentRange
import ClassicalFPP.SectionFourCompactAdjointBracket
import ClassicalFPP.ClassicalGroup
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticMatrixKilling
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DerivedCartanInvolution

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private theorem complexified_fixed {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (θ : L ≃ₗ⁅ℝ⁆ L) {X : ℂ ⊗[ℝ] L}
    (hX : X ∈ complexifiedLieSubalgebra (fixedLieSubalgebra θ)) :
    complexificationLieEquiv θ X = X := by
  obtain ⟨z, rfl⟩ := hX
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a x =>
    change a ⊗ₜ[ℝ] θ x.val = a ⊗ₜ[ℝ] x.val
    rw [(mem_fixedLieSubalgebra θ _).mp x.property]
  | add z w hz hw => simpa only [map_add, hz, hw]

private theorem complexified_negative {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (θ : L ≃ₗ⁅ℝ⁆ L) {X : ℂ ⊗[ℝ] L}
    (hX : X ∈ (Module.End.eigenspace θ.toLinearMap (-1)).baseChange ℂ) :
    complexificationLieEquiv θ X = -X := by
  rw [Submodule.baseChange_eq_span] at hX
  refine Submodule.span_induction (p := fun z _ ↦ complexificationLieEquiv θ z = -z)
    ?_ ?_ ?_ ?_ hX
  · rintro _ ⟨x, hx, rfl⟩
    change (1 : ℂ) ⊗ₜ[ℝ] θ x = -((1 : ℂ) ⊗ₜ[ℝ] x)
    have h := Module.End.mem_eigenspace_iff.mp hx
    change θ x = (-1 : ℝ) • x at h
    rw [h, neg_one_smul, TensorProduct.tmul_neg]
  · simp
  · intro x y _ _ hx hy
    rw [map_add, hx, hy, neg_add]
  · intro a x _ hx
    rw [map_smul, hx, smul_neg]

/-- The complexification of the real fixed subalgebra is the full fixed
subalgebra of the complexified involution. No Cartan pair is assumed. -/
theorem complexified_fixed_iff {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : Function.Involutive θ) (X : ℂ ⊗[ℝ] L) :
    X ∈ complexifiedLieSubalgebra (fixedLieSubalgebra θ) ↔
      complexificationLieEquiv θ X = X := by
  constructor
  · exact complexified_fixed θ
  · intro h
    have hc := (isCompl_complexified_cartan_eigenspaces θ hθ).symm
    have hs : X ∈ (complexifiedLieSubalgebra (fixedLieSubalgebra θ)).toSubmodule ⊔
        (Module.End.eigenspace θ.toLinearMap (-1)).baseChange ℂ := by
      rw [hc.sup_eq_top]
      trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hs
    rw [map_add, complexified_fixed θ ha, complexified_negative θ hb] at h
    have he : -b = b := add_left_cancel h
    have hz : (2 : ℂ) • b = 0 := calc
      _ = b + b := two_smul _ _
      _ = -b + b := congrArg (· + b) he.symm
      _ = 0 := neg_add_cancel _
    have hb₀ : b = 0 := (smul_eq_zero.mp hz).resolve_left (by norm_num)
    change a + b ∈ (complexifiedLieSubalgebra (fixedLieSubalgebra θ)).toSubmodule
    simpa only [hb₀, add_zero] using ha

variable (r : ℕ)
local notation "spR" => LieAlgebra.Symplectic.sp (Fin r) ℝ

local instance : IsKilling ℝ spR := isKilling_sp

theorem symplecticNegativeTranspose_involutive :
    Function.Involutive (symplecticNegativeTranspose (ι := Fin r)) := by
  intro X
  apply Subtype.ext
  change -(-X.val.transpose).transpose = X.val
  simp

/-- Negative transpose is a Cartan involution for the original real
symplectic matrix algebra, in every rank. -/
theorem symplecticNegativeTranspose_isCartan :
    IsCartanInvolution (symplecticNegativeTranspose (ι := Fin r)) := by
  let θ := symplecticNegativeTranspose (ι := Fin r)
  have hp := posDef_derived_cartanForm_of_faithful_matrix θ (spR).incl
    (fun _ _ h ↦ Subtype.ext h) (fun _ ↦ rfl)
  letI : HasCentralRadical ℝ spR := hasCentralRadical_of_posDef_derived_cartanForm θ hp
  exact isCartanInvolution_of_posDef_derived θ (symplecticNegativeTranspose_involutive r) hp

/-- The actual compact tangent inclusion has the complete fixed-subalgebra
image in the original real symplectic complexification. -/
theorem compactOriginalTangentInclusion_range :
    (compactOriginalTangentInclusion r).range =
      complexifiedLieSubalgebra (fixedLieSubalgebra
        (symplecticNegativeTranspose (ι := Fin r))) := by
  let θ := symplecticNegativeTranspose (ι := Fin r)
  let e := symplecticComplexification (I := Fin r)
  have ht (X : ℂ ⊗[ℝ] spR) :
      (e (complexificationLieEquiv θ X)).val = -(e X).val.transpose :=
    symplecticComplexification_theta θ (fun _ ↦ rfl) X
  have hi (Z) : e (compactOriginalTangentInclusion r Z) =
      compactDefiningSymplecticLieHom r Z := by
    change e (e.symm (compactDefiningSymplecticLieHom r Z)) = _
    exact e.apply_symm_apply _
  ext X
  rw [complexified_fixed_iff θ (symplecticNegativeTranspose_involutive r)]
  constructor
  · rintro ⟨Z, rfl⟩
    apply e.injective
    apply Subtype.ext
    change (e (complexificationLieEquiv θ (compactOriginalTangentInclusion r Z))).val =
      (e (compactOriginalTangentInclusion r Z)).val
    rw [ht, hi]
    exact compactDefiningSymplecticLieHom_fixed r Z
  · intro hX
    have hH : -(e X).val.transpose = (e X).val := by rw [← ht, hX]
    obtain ⟨Z, hZ⟩ := (compactDefiningSymplecticLieHom_mem_range_iff r (e X)).mpr hH
    refine ⟨Z, ?_⟩
    apply e.injective
    change e (compactOriginalTangentInclusion r Z) = e X
    rw [hi]
    exact hZ

/-- The original real symplectic Cartan pair, with its constructed compact
coordinate algebra, faithful inclusion and original rational adjoint action. -/
def originalSymplecticCartanPair : CartanPair (compactSymplecticCoordinateAlgebra r) spR where
  theta := symplecticNegativeTranspose
  isCartan := symplecticNegativeTranspose_isCartan r
  inclusion := compactOriginalTangentInclusion r
  injective_inclusion := compactOriginalTangentInclusion_injective r
  range_eq_fixed := compactOriginalTangentInclusion_range r
  adjoint := compactOriginalAdjoint r
  adjoint_bracket := compactOriginalAdjoint_bracket r
  adjoint_differential := compactOriginalAdjoint_differential r

end ClassicalFPP.SectionFour
