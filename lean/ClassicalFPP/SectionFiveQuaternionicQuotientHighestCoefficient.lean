import ClassicalFPP.HermitianHighestLine
import ClassicalFPP.SectionFiveQuaternionicCompactHighestSpace
import ClassicalFPP.SectionFiveQuaternionicCompactHermitianForm
import ClassicalFPP.CompactOrthogonality

/-! The actual highest Hermitian coefficient on a compact inducing quotient. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 200000

namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ) (τ : CompactType (quaternionicCompactCoordinateAlgebra (n + 1)))
local notation "g" => LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ
local notation "h" => minusculeCartan (I := Fin (n + 1))
local notation "V" => (Fin τ.dim → ℂ)

private local instance quotientCoefficientComodule :
    TauCeti.Comodule ℂ (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra (n + 1)) V := τ.action
private local instance quotientCoefficientLieRingModule : LieRingModule g V :=
  LieRingModule.compLieHom V ((lieAction V).comp
    (quaternionicCompactDefiningLieEquiv (n + 1)).symm.toLieHom)
private local instance quotientCoefficientLieModule : LieModule ℂ g V :=
  LieModule.compLieHom V ((lieAction V).comp
    (quaternionicCompactDefiningLieEquiv (n + 1)).symm.toLieHom)

/-- The highest Hermitian coefficient descends through every actual compact
quotient detecting the prescribed highest vector and preserving the Cartan. -/
theorem originalCompactType_highest_coefficient_descends
    (μ : Weight (n + 1)) (v : V)
    (hv : IsHighestWeightVector h (minusculePositiveAlgebra n)
      (minusculeRowWeight (fun i ↦ (μ i : ℂ))) v)
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (f : V →ₗ[ℂ] W) (hf : Function.Surjective f)
    (hker : ∀ i : Fin (n + 1), ∀ u : V, f u = 0 →
      f (quaternionicCompactMatrixAction (n + 1) τ.action
        (minusculeDiagonal (Pi.single i 1)).val u) = 0)
    (hfv : f v ≠ 0) :
    ∃ p : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ, p.IsSymm ∧
      (∀ u : V, u ≠ 0 → 0 < (p u u).re) ∧
      (∀ X : g, ∀ u w : V,
        p (quaternionicCompactMatrixAction (n + 1) τ.action X u) w =
          p u (quaternionicCompactMatrixAction (n + 1) τ.action (compactSymplecticAdjoint X) w)) ∧
      ∃ l : W →ₗ[ℂ] ℂ, ∀ u : V, l (f u) = p v u := by
  obtain ⟨p, hs, ha, hp⟩ := quaternionicCompact_exists_positive_adjoint_form (n + 1) τ.action
  letI : InnerProductSpace.Core ℂ V := positiveHermitianCore p hs hp
  letI : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  letI : SeminormedAddCommGroup V := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)
  letI : InnerProductSpace ℂ V := InnerProductSpace.ofCore inferInstance
  let A : Fin (n + 1) → Module.End ℂ V := fun i ↦
    quaternionicCompactMatrixAction (n + 1) τ.action (minusculeDiagonal (Pi.single i 1)).val
  have hA (i : Fin (n + 1)) (u w : V) : ⟪A i u, w⟫_ℂ = ⟪u, A i w⟫_ℂ := by
    have hdiag : compactSymplecticAdjoint (minusculeDiagonal (Pi.single i 1)).val =
        (minusculeDiagonal (Pi.single i 1)).val := by
      apply Subtype.ext
      ext (j | j) (k | k) <;>
        simp [compactSymplecticAdjoint, minusculeDiagonal, SectionFour.symplecticLevi,
          SectionFour.symplecticLeviMatrix, Matrix.conjTranspose_apply, Matrix.fromBlocks,
          Matrix.diagonal_apply, Pi.single_apply] <;> split_ifs <;> simp_all
    change p (A i u) w = p u (A i w)
    simpa only [A, hdiag] using ha (minusculeDiagonal (Pi.single i 1)).val u w
  have hline : (⨅ i, Module.End.eigenspace (A i) (μ i : ℂ)) = ℂ ∙ v := by
    have hspaces : (⨅ i, Module.End.eigenspace (A i) (μ i : ℂ)) =
        quaternionicCompactDiagonalWeightSpace (n + 1) τ.action (fun i ↦ (μ i : ℤ)) := by
      ext u
      rw [mem_quaternionicCompactDiagonalWeightSpace]
      simp only [Submodule.mem_iInf, Module.End.mem_eigenspace_iff, A, Int.cast_natCast]
    have hv' : IsHighestWeightVector h (minusculePositiveAlgebra n)
        (minusculeRowWeight (fun i ↦ ((μ i : ℤ) : ℂ))) v := by
      simpa only [Int.cast_natCast] using hv
    exact hspaces.trans (originalCompactType_highest_torusSpace_eq_span n τ
      (fun i ↦ (μ i : ℤ)) v hv')
  obtain ⟨l, hl⟩ := exists_functional_of_detected_highest_line A (fun i ↦ (μ i : ℂ))
    hA v hline f hf hker hfv
  exact ⟨p, hs, hp, ha, l, hl⟩

end ClassicalFPP.SectionFive
