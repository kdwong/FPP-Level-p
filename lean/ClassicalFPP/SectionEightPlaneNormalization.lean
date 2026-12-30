import ClassicalFPP.SectionEightDiagonalBasis
import ClassicalFPP.SectionEightScalarElement
import AlgebraicFPP.RealRootNormalization

/-! Real normalization of the noncompact root vector on any pair of distinct axes. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.DiagonalChamber

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P}
  {n r δ : ℕ} {C : StarCoordinates D n} {x : Fin n → ℝ} (T : DiagonalChamber C x)
local notation "𝔤" => ℂ ⊗[ℝ] g
open StarCoordinates

include T in
theorem plane_normalization (hD : D.HasKillingNorm) (i j : Fin n) (hij : i ≠ j) :
    ∃ b : ℝ, 0 < b ∧
      complexificationConjugation g (C.positivePlane i j) = (b:ℂ)^2 • C.negativePlane i j := by
  have h : T.basis i + T.basis j ∈ Set.range T.cartan.rootSystem.root := by
    rw [T.root_range]
    refine ⟨?_,Or.inr ⟨i,j,hij,Or.inr (Or.inl rfl)⟩⟩
    intro hz
    have hh := congrArg (fun u ↦ T.basis.repr u i) hz
    simp [hij,hij.symm] at hh
  obtain ⟨α,hα⟩ := h
  refine P.root_normalization T.cartan (T.stable_adjoint hD) α ?_ ?_
    (C.plane_sl2 hij) (C.positivePlane_mem i j)
  · intro Z
    obtain ⟨U,rfl⟩ := T.embed.surjective Z
    change ⁅((U : P.k) : 𝔤),C.positivePlane i j⁆ =
      T.cartan.rootSystem.root α (T.embed U) • C.positivePlane i j
    rw [hα,LinearMap.add_apply,T.basis_apply,T.basis_apply,T.embed.symm_apply_apply,
      C.basis_apply,C.basis_apply]
    exact (C.plane_weights i j U).1
  intro Z
  obtain ⟨U,rfl⟩ := T.embed.surjective Z
  change ⁅((U : P.k) : 𝔤),C.negativePlane i j⁆ =
    -(T.cartan.rootSystem.root α (T.embed U)) • C.negativePlane i j
  rw [hα,LinearMap.add_apply,T.basis_apply,T.basis_apply,T.embed.symm_apply_apply,
    C.basis_apply,C.basis_apply]
  exact (C.plane_weights i j U).2

end ClassicalFPP.SectionEight.DiagonalChamber
