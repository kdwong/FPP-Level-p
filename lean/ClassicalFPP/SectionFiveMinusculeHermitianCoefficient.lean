import ClassicalFPP.SectionFiveMinusculeNormalizedCoefficient
import ClassicalFPP.SectionFiveCompactSymplecticRealForm

/-! The exact Hermitian highest coefficient of every admissible signed shift. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 200000

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ}
local notation "g" => LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ
local notation "h" => minusculeCartan (I := Fin (n + 1))
local notation "P" => minusculePositiveAlgebra n
local notation "E" => (Fin (n + 1) ⊕ Fin (n + 1) → ℂ)

private local instance hermitianCoefficientDefiningLieRing : LieRingModule g E :=
  LieRingModule.compLieHom E minusculeDefiningLieHom
private local instance hermitianCoefficientDefiningLieModule : LieModule ℂ g E :=
  LieModule.compLieHom E minusculeDefiningLieHom

private theorem simpleRoot_adjoint (a : Fin n ⊕ Unit) :
    compactSymplecticAdjoint (minusculeSimpleSymplecticRoot n a) =
      -minusculeOpposite (minusculeSimpleSymplecticRoot n a) := by
  apply Subtype.ext
  change (minusculeSimpleSymplecticRoot n a).val.conjTranspose =
    -(minusculeOpposite (minusculeSimpleSymplecticRoot n a)).val
  rw [minusculeOpposite_apply, neg_neg]
  cases a with
  | inl a =>
    ext (i | i) (j | j) <;>
      simp [compactSymplecticAdjoint, minusculeSimpleSymplecticRoot,
        minusculeDifferenceRoot, SectionFour.symplecticLevi,
        SectionFour.symplecticLeviMatrix, Matrix.fromBlocks, Matrix.conjTranspose_apply,
        Matrix.single_apply]
  | inr a =>
    ext (i | i) (j | j) <;>
      simp [compactSymplecticAdjoint, minusculeSimpleSymplecticRoot,
        minusculeLongRoot, SectionFour.symplecticUpper,
        SectionFour.symmetricRoot, Matrix.fromBlocks, Matrix.conjTranspose_apply,
        Matrix.single_apply]

variable {M : Type*} [AddCommGroup M] [Module ℂ M]
  [LieRingModule (LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ) M]
  [LieModule ℂ (LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ) M]

private theorem hermitian_highest_negative_zero
    (p : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ)
    (hp : ∀ X : g, ∀ v w : M, p ⁅X, v⁆ w = p v ⁅compactSymplecticAdjoint X, w⁆)
    (χ : Module.Dual ℂ h) (v : M) (hv : IsHighestWeightVector h P χ v)
    (H : h) (hpos : P = positiveRootSubalgebra h H)
    (X : positiveRootSubalgebra h (-H)) (w : M) : p v ⁅(X : g), w⁆ = 0 := by
  let S : LieSubalgebra ℂ g :=
    { carrier := {Y | ∀ z : M, p v ⁅minusculeOpposite Y, z⁆ = 0}
      zero_mem' := by intro z; simp
      add_mem' := by
        intro Y Z hY hZ z
        rw [map_add, add_lie, map_add, hY z, hZ z, add_zero]
      smul_mem' := by
        intro c Y hY z
        rw [map_smul, smul_lie, map_smul, hY z, smul_zero]
      lie_mem' := by
        intro Y Z hY hZ z
        have he := congrArg (p v) (leibniz_lie (minusculeOpposite Y) (minusculeOpposite Z) z)
        rw [map_add, hY, hZ, add_zero] at he
        simpa only [LieEquiv.map_lie] using he.symm }
  have hs : P ≤ S := by
    rw [minusculePositiveAlgebra, LieSubalgebra.lieSpan_le]
    rintro Y ⟨a, rfl⟩
    intro z
    have he := hp (minusculeSimpleSymplecticRoot n a) v z
    rw [hv.2.2 _ (LieSubalgebra.subset_lieSpan (Set.mem_range_self a)),
      map_zero, LinearMap.zero_apply, simpleRoot_adjoint, neg_lie, map_neg] at he
    exact neg_eq_zero.mp he.symm
  have hx : minusculeOpposite (X : g) ∈ P := by
    rw [hpos]
    simpa only [neg_neg] using minusculeOpposite_positive (-H) (X : g) X.property
  have hz := hs hx w
  change p v ⁅minusculeOpposite (minusculeOpposite (X : g)), w⁆ = 0 at hz
  rw [minusculeOpposite_involutive (X : g)] at hz
  exact hz

private theorem highest_coefficient_unique [LieModule.IsIrreducible ℂ g M]
    (H : h) (hreg : ∀ α : (h).root, (α.1 H).re ≠ 0)
    (χ : Module.Dual ℂ h) (v : M)
    (hv : IsHighestWeightVector h (positiveRootSubalgebra h H) χ v)
    (f l : Module.Dual ℂ M)
    (hf : ∀ X : positiveRootSubalgebra h (-H), ∀ w, f ⁅(X : g), w⁆ = 0)
    (hl : ∀ X : positiveRootSubalgebra h (-H), ∀ w, l ⁅(X : g), w⁆ = 0)
    (he : f v = l v) : f = l := by
  have hr (a : Module.Dual ℂ h) (ha : rootSpace h (a : h → ℂ) ≠ ⊥)
      (hz : (a H).re = 0) : a = 0 := by
    by_contra hne
    let α : LieModule.Weight ℂ h g := ⟨a, ha⟩
    have hn : α.IsNonZero := fun hh ↦ hne (DFunLike.coe_injective hh)
    exact hreg ⟨α, by simpa [LieSubalgebra.root] using hn⟩ hz
  have hbv (Y : g) (hY : Y ∈ nonnegativeRootSubalgebra h H) :
      ∃ c : ℂ, ⁅Y, v⁆ = c • v := by
    have hsum := nonnegative_rootSubalgebra_eq_cartan_sup_positive h H hr
    obtain ⟨A, hA, Z, hZ, heq⟩ := Submodule.mem_sup.mp
      (show Y ∈ (minusculeCartan (I := Fin (n + 1))).toSubmodule ⊔
        (positiveRootSubalgebra h H).toSubmodule from hsum ▸ hY)
    refine ⟨χ ⟨A, hA⟩, ?_⟩
    rw [← heq, add_lie, hv.2.2 Z hZ, add_zero]
    exact (LieModule.mem_weightSpace _ _).mp hv.2.1 ⟨A, hA⟩
  exact annihilatingLinearMap_eq_of_complementary_eigenvector
    (positiveRootSubalgebra h (-H)) (nonnegativeRootSubalgebra h H)
    (negative_sup_nonnegative_rootSubalgebra_eq_top h H) v hv.1 hbv f l
    (fun X hX w ↦ hf ⟨X, hX⟩ w) (fun X hX w ↦ hl ⟨X, hX⟩ w) he

/-- The Hermitian contraction of an admissible highest tensor is the
prescribed defining basis vector multiplied by the square norm of the
original highest vector. -/
theorem exists_minuscule_tensor_hermitian_coefficient
    [Module.Finite ℂ M] [LieModule.IsIrreducible ℂ g M]
    (μ : Weight (n + 1)) (hμ : Antitone μ) (v : M)
    (hv : IsHighestWeightVector h P (minusculeRowWeight (fun j ↦ (μ j : ℂ))) v)
    (p : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ)
    (hp : ∀ X : g, ∀ v w : M, p ⁅X, v⁆ w = p v ⁅compactSymplecticAdjoint X, w⁆)
    (σ : Fin (n + 1) ⊕ Fin (n + 1))
    (hshift : Antitone (minusculeShift μ σ) ∧ ∀ j, 0 ≤ minusculeShift μ σ j) :
    ∃ t : M ⊗[ℂ] E, IsHighestWeightVector h P
      (minusculeRowWeight (fun j ↦ (μ j : ℂ)) + minusculeSignedWeight σ) t ∧
      tensorDualHomLinearEquiv M E t (p v) = p v v • Pi.single σ 1 := by
  obtain ⟨H, hreg, hpos, l, hl, _, hN, t, ht, hc⟩ :=
    exists_minuscule_tensor_normalized_coefficient μ hμ v hv σ hshift
  have he : p v = p v v • l := by
    apply highest_coefficient_unique H hreg _ v (hpos ▸ hv)
    · exact hermitian_highest_negative_zero p hp _ v hv H hpos
    · intro X w
      simp only [LinearMap.smul_apply, hN, smul_zero]
    · simp only [LinearMap.smul_apply, hl, smul_eq_mul, mul_one]
  refine ⟨t, ht, ?_⟩
  exact (congrArg (tensorDualHomLinearEquiv M E t) he).trans
    (((tensorDualHomLinearEquiv M E t).map_smul (p v v) l).trans
      (congrArg (fun z : E ↦ p v v • z) hc))

end ClassicalFPP.SectionFive
