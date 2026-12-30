import AlgebraicFPP.SphericalStabilizerIntegral
import AlgebraicFPP.SphericalStabilizerPoints
import AlgebraicFPP.Symplectic.RealStabilizer

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups WithConv
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV
open RationalComodule CompactHecke

variable {A B : Type} [CommRing A] [HopfAlgebra ℝ A]
    [CommRing B] [HopfAlgebra ℂ B]
local notation "C" => ℂ ⊗[ℝ] A

variable {g : Type} [LieRing g] [LieAlgebra ℝ g]
    [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]

/-- The fixed set of the canonical conjugation on the complexified
Lie algebra is precisely the image of the real Lie algebra. -/
theorem exists_real_lie_element (H : ℂ ⊗[ℝ] g)
    (hH : complexificationConjugation g H = H) :
    ∃ S : g, (1 : ℂ) ⊗ₜ[ℝ] S = H := by
  have h (Y : ℂ ⊗[ℝ] g) : ∃ y : g, (1 : ℂ) ⊗ₜ[ℝ] y =
      (1 / 2 : ℝ) • (Y + complexificationConjugation g Y) := by
    induction Y with
    | zero => exact ⟨0, by simp⟩
    | tmul z a =>
      refine ⟨z.re • a, ?_⟩
      rw [complexificationConjugation_tmul, ← TensorProduct.smul_tmul,
        ← TensorProduct.add_tmul, TensorProduct.smul_tmul']
      congr 1
      apply Complex.ext <;> simp [Complex.real_smul] <;> ring
    | add u v hu hv =>
      obtain ⟨x, hx⟩ := hu
      obtain ⟨y, hy⟩ := hv
      refine ⟨x+y, ?_⟩
      rw [TensorProduct.tmul_add, hx, hy, ← smul_add, map_add]
      congr 1
      abel
  obtain ⟨S,hs⟩ := h H
  refine ⟨S, hs.trans ?_⟩
  rw [hH, ← two_smul ℝ, smul_smul]
  norm_num

namespace CompactRealization

variable (K : CompactRealization A) [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
    {P : CartanPair A g} (hP : P.AdjointDefinedOverReal)

include K hP in
/-- The algebraic stabilizer of a real Lie algebra element in the compact
group has a bi-invariant integral of total mass one. -/
theorem stabilizer_integral (H : ℂ ⊗[ℝ] g) (hH : complexificationConjugation g H = H) :
    let U := rationalStabilizerCoordinate P.adjoint H
    ∃ Λ : Module.Dual ℂ U, Λ 1 = 1 ∧ IsLeftIntegral (toConv Λ) ∧
      ∀ t : Points U, ∀ b, Λ (atPoint t.ofConv (inferInstance : TauCeti.Comodule ℂ U U) b) = Λ b := by
  obtain ⟨S, rfl⟩ := exists_real_lie_element H hH
  let r := rationalStabilizerRestriction P.adjoint ((1 : ℂ) ⊗ₜ[ℝ] S)
  exact K.subgroup_integral r (rationalStabilizerRestriction_surjective _ _)
    (CompactMultiplicity.real_stabilizer_kernel hP S r (rationalStabilizerRestriction_kernel _ _))

end CompactRealization
end ClassicalFPP.ABPTV
