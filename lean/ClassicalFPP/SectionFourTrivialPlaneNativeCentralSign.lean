import ClassicalFPP.SectionFourTrivialPlaneOrthogonalTypes


noncomputable section

set_option quotPrecheck false

open Matrix LieAlgebra LieModule Representation WithConv
open Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin 3) ℝ) := isKilling_sp

local notation "G" => Matrix.GeneralLinearGroup (Fin 3) ℂ
local notation "A" => compactSymplecticCoordinateAlgebra 3
local notation "p" => lemma47NativePointOfMatrixHom 3

private theorem scalar_of_central_involution
    {H U : Type*} [Group H] [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U] [Nontrivial U]
    (ρ : Representation ℂ H U) [IsIrreducible ρ] (g : H)
    (hcomm : ∀ h, g * h = h * g) (hsq : g * g = 1) :
    ∃ μ : ℂ, μ ^ 2 = 1 ∧ ∀ u, ρ g u = μ • u := by
  let D : Representation.IntertwiningMap ρ ρ :=
    ⟨ρ g, fun h ↦ by
      apply LinearMap.ext
      intro u
      change ρ g (ρ h u) = ρ h (ρ g u)
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, hcomm h]⟩
  obtain ⟨μ, hμ⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := ρ)).2 D
  have hscalar (u : U) : ρ g u = μ • u := by
    simpa only [D, IntertwiningMap.algebraMap_apply, IntertwiningMap.smul_apply,
      IntertwiningMap.coe_one, IntertwiningMap.coe_mk, id_eq] using (DFunLike.congr_fun hμ u).symm
  have hD : ρ g * ρ g = 1 := by
    rw [← map_mul, hsq, map_one]
  obtain ⟨u, hu⟩ := exists_ne (0 : U)
  refine ⟨μ, (smul_left_injective ℂ hu) ?_, hscalar⟩
  calc
    μ ^ 2 • u = ρ g (ρ g u) := by simp only [hscalar, pow_two, mul_smul]
    _ = (1 : ℂ) • u := by
      simpa only [Module.End.mul_apply, Module.End.one_apply, one_smul] using
        DFunLike.congr_fun hD u

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
/-- The central involution acts by a scalar on an irreducible rational
general linear constituent. -/
theorem planeNativeCentralSign (δ : CompactType A) :
    ∃ eigenvalue : ℂ, eigenvalue ^ 2 = 1 ∧
      ∀ u : Fin δ.dim → ℂ, atPoint (p (-(1 : G))).ofConv δ.action u = eigenvalue • u := by
  let K := WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)
  let ρ : Representation ℂ K (Fin δ.dim → ℂ) := pointRepresentation δ.action
  letI : Nontrivial (Fin δ.dim → ℂ) := δ.simple.1
  letI : IsIrreducible ρ :=
    pointRepresentation_irreducible (compactCoordinateAlgebraicPointsSeparate 3) δ.action δ.simple.2
  let z : K := p (-(1 : G))
  have hp : Function.Surjective p := by
    intro q
    let Q : G := (originalNativeSymplecticMatrixCoordinates 3).points q
    have hQ : (originalNativeSymplecticMatrixCoordinates 3).points
        (lemma47NativePointOfMatrix 3 Q) = Q := lemma47NativePointOfMatrix_apply 3 Q
    exact ⟨Q, lemma47NativePoint_injective 3 hQ⟩
  have hcomm (q : K) : z * q = q * z := by
    obtain ⟨g, rfl⟩ := hp q
    change p (-(1 : G)) * p g = p g * p (-(1 : G))
    rw [← map_mul, ← map_mul, neg_mul, mul_neg, one_mul, mul_one]
  have hsq : z * z = 1 := by
    change p (-(1 : G)) * p (-(1 : G)) = 1
    rw [← map_mul, neg_mul_neg, one_mul, map_one]
  exact scalar_of_central_involution ρ z hcomm hsq

end ClassicalFPP.SectionFour.RealPlane
