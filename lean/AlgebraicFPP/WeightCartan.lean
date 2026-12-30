import AlgebraicFPP.WeightTangent
import ClassicalFPP.RationalCompactGKModule

/-! The transformed tangent vector belongs to the same compact Cartan subalgebra.
Here one uses nilpotence and the normalizer property of a Cartan subalgebra. -/
noncomputable section
open LieAlgebra Module TauCeti.Comodule
open scoped TensorProduct
namespace ClassicalFPP.WeightLattice
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 540000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A L : Type} [CommRing A] [HopfAlgebra ℂ A]
  [LieRing L] [LieAlgebra ℂ L] [LieRing.IsNilpotent L]
  (j : L →ₗ⁅ℂ⁆ AlgebraicGroupLieAlgebra ℂ A)

/-- Every element of a nilpotent Lie algebra preserves all generalized
eigenspaces of any given element. -/
private theorem stable_degree (H Y : L) (a : ℂ) (x : A)
    (hx : x ∈ Module.End.maxGenEigenspace (j H).val.toLinearMap a) :
    (j Y).val x ∈ Module.End.maxGenEigenspace (j H).val.toLinearMap a := by
  let f := (lieAction (B := A) A).comp j
  letI := LieRingModule.compLieHom A f
  letI := LieModule.compLieHom A f
  have hv : x ∈ (lieAction A (j H)).maxGenEigenspace a := by
    rw [regular_lieAction_eq_derivation]
    exact hx
  have hw : lieAction A (j Y) x ∈ (lieAction A (j H)).maxGenEigenspace a :=
    (LieModule.genWeightSpaceOf A a H).lie_mem (x := Y) (m := x) hv
  rw [regular_lieAction_eq_derivation, regular_lieAction_eq_derivation] at hw
  exact hw

/-- Changing the degrees in the regular representation centralizes the
whole nilpotent subalgebra, even for generalized eigenspaces. -/
theorem centralizes (H : L) {W : Submodule ℤ ℂ} (h : Supported (j H).val W)
    (χ : W →ₗ[ℤ] ℂ) (N : AlgebraicGroupLieAlgebra ℂ A)
    (hN : ∀ a : W, ∀ x ∈ (lieAction A (j H)).maxGenEigenspace (a : ℂ),
       lieAction A N x = χ a • x) (Y : L) :
    ⁅j Y, N⁆ = 0 := by
  rw [regular_lieAction_eq_derivation, regular_lieAction_eq_derivation] at hN
  apply Subtype.ext
  apply Derivation.ext
  intro x
  change (j Y).val (N.val x) - N.val ((j Y).val x) = 0
  apply sub_eq_zero.mpr
  induction x using homogeneous_induction (j H).val W h with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | mem a x hx =>
    have h₁ : N.val x = χ a • x := hN a x hx
    have h₂ : N.val ((j Y).val x) = χ a • (j Y).val x :=
      hN a _ (stable_degree j H Y _ x hx)
    rw [h₁, h₂]
    exact map_smul (j Y).val.toLinearMap _ _

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  {P : CartanPair A₀ g₀} (D : CompactWeightData P)

local notation "J" => P.compactTangentEquiv.toLieHom.comp D.h.incl

/-- Prescribing an additive function on the degrees of a Cartan element
prescribes its values on all highest weights simultaneously. -/
theorem cartan_change (H : D.h) {W : Submodule ℤ ℂ} (h : Supported ((J) H).val W)
    (χ : W →ₗ[ℤ] ℂ) :
    ∃ Y : D.h, ∀ (τ : CompactType A₀) (μ : Dual ℂ D.h), D.IsHighestWeight τ μ →
      ∃ ha : μ H ∈ W, μ Y = χ ⟨μ H,ha⟩ := by
  obtain ⟨N,hN⟩ := tangent_of_degrees ((J) H) h χ
  have hy : P.compactTangentEquiv.symm N ∈ D.h := by
    rw [← LieSubalgebra.IsCartanSubalgebra.self_normalizing (H := D.h),
      LieSubalgebra.mem_normalizer_iff']
    intro y hy
    suffices ⁅y, P.compactTangentEquiv.symm N⁆ = 0 by rw [this]; exact D.h.zero_mem
    apply P.compactTangentEquiv.injective
    rw [LieHom.map_lie, map_zero, show P.compactTangentEquiv.toLieHom
      (P.compactTangentEquiv.symm N) = N from P.compactTangentEquiv.apply_symm_apply N]
    exact centralizes (J) H h χ N (hN _) ⟨y,hy⟩
  let Y : D.h := ⟨_, hy⟩
  have hY : (J) Y = N := P.compactTangentEquiv.apply_symm_apply N
  refine ⟨Y, fun τ μ hμ ↦ ?_⟩
  obtain ⟨v,hv,hw,_⟩ := hμ
  letI := τ.action
  have he : lieAction _ ((J) H) v = μ H • v := hw H
  have ha := degree_mem ((J) H) h hv he
  refine ⟨ha, ?_⟩
  apply smul_left_injective ℂ hv
  have he' : lieAction _ ((J) Y) v = μ Y • v := hw Y
  change μ Y • v = χ ⟨μ H,ha⟩ • v
  rw [← he', hY]
  exact hN _ ⟨μ H,ha⟩ v (End.eigenspace_le_maxGenEigenspace (End.mem_eigenspace_iff.mpr he))

end ClassicalFPP.WeightLattice
