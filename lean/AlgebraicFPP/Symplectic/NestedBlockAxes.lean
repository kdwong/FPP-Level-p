import AlgebraicFPP.Symplectic.NestedBlockCoordinates

/-! The two inclusions of a fine Levi agree on every common diagonal axis. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1040000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.NestedNormalizedParabolicData
open SectionTen UnitaryMatrixCoordinates

variable {A₀ B₁ B₂ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B₁] [HopfAlgebra ℂ B₁] [CommRing B₂] [HopfAlgebra ℂ B₂]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  {Q₁ : ProperThetaStableParabolic P B₁} [Q₁.ambientPair.Presentation]
  {Q₂ : ProperThetaStableParabolic P B₂} [Q₂.ambientPair.Presentation]
  (N : NestedNormalizedParabolicData Q₁ Q₂)

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {S : GKCoordinates (ℂ ⊗[ℝ] A) g} [S.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext S p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (U : C.BlockInductionCoordinates d B D)
  {a : B₂ ≃ₐc[ℂ] (ℂ ⊗[ℝ] A)} {j : g ≃ₗ⁅ℂ⁆ Q₂.l}
  (u : Identifies Q₂.leviPair S a j)


theorem relative_levi_preimage (r : U.RelativeCoordinates N.relative u)
    (x : Q₁.l) (hx : j.symm (LieSubalgebra.inclusion N.levi_le x) ∈ U.levi) :
    (r.levi.symm x).val = j.symm (LieSubalgebra.inclusion N.levi_le x) := by
  let y : U.levi := ⟨_,hx⟩
  let z := LieSubalgebra.inclusion U.levi_le y
  have he : r.parabolic z = N.relativeLeviInParabolic x := by
    apply Subtype.ext
    exact (r.parabolic_eq z).symm.trans (j.apply_symm_apply _)
  have hr : r.levi y = x := by
    have h := r.projection z
    rw [he,show U.projection z = y from U.projection_levi y] at h
    exact h.symm.trans ((N.projection_eq (N.relativeLeviInParabolic x)).trans
      (Q₁.projection_levis x))
  exact congrArg Subtype.val
    ((congrArg r.levi.symm hr.symm).trans (r.levi.symm_apply_apply y))

theorem relative_cartan_axis (r : U.RelativeCoordinates N.relative u)
    (x : Q₁.l) (i : Fin (p+q))
    (hx : C.lie (j.symm (LieSubalgebra.inclusion N.levi_le x)) =
      Matrix.single i i 1) :
    C.lie (r.levi.symm x).val = Matrix.single i i 1 := by
  have hm : j.symm (LieSubalgebra.inclusion N.levi_le x) ∈ U.levi := by
    apply (U.levi_entries _).mpr
    intro a b hab
    rw [hx]
    by_cases h : a = i
    · subst a
      have hb : b ≠ i := fun h ↦ hab (congrArg d.coordinateBlock h.symm)
      simp [Matrix.single_apply,hb,Ne.symm hb]
    · simp [Matrix.single_apply,h,Ne.symm h]
  rw [N.relative_levi_preimage U u r x hm,hx]

end ClassicalFPP.SectionFour.NestedNormalizedParabolicData
