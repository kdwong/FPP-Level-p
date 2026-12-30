import SharedGK.Modules.Basic
import ClassicalFPP.SectionThreeCasimir
import ClassicalFPP.CompactCasimirTransition

noncomputable section
open scoped BigOperators
set_option autoImplicit false

namespace ClassicalFPP.SectionThree

/-- Lemma 3.9. Here R is the algebra of scalar functions and V the space of
sections. The connection Laplacian and the Casimir differ by the scalar d.
No commutator identity is assumed. -/
theorem lemma39
    {ι R U V T : Type*} [Fintype ι] [CommRing R] [Algebra ℂ R]
    [AddCommGroup V] [Module R V] [Module ℂ V] [IsScalarTower ℂ R V]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup T] [Module ℂ T]
    (D : ι → R → R) (nabla : ι → V → V)
    (hadd : ∀ i v w, nabla i (v + w) = nabla i v + nabla i w)
    (hLeibniz : ∀ i g v, nabla i (g • v) = D i g • v + g • nabla i v)
    (C M N : Module.End ℂ V) (i : U →ₗ[ℂ] V) (p : V →ₗ[ℂ] T)
    (f : R) (b ρ u cU cT κ d : ℂ)
    (hC : ∀ v, C v = -(∑ j, nabla j (nabla j v)) + d • v)
    (hM : ∀ v, M v = f • v) (hN : ∀ v, N v = ∑ j, D j f • nabla j v)
    (hΔ : b • (-(∑ j, D j (D j f))) = (2 * ρ) • f)
    (hU : C.comp i = cU • i) (hT : p.comp C = cT • p)
    (hne : p.comp (M.comp i) ≠ 0)
    (hκ : p.comp (((u + ρ) • M - b • N).comp i) = (u + κ) • p.comp (M.comp i)) :
    κ = b * (cT - cU) / 2 := by
  refine compact_casimir_transition_constant C M N i p b ρ u cU cT κ ?_ hU hT hne hκ
  apply LinearMap.ext
  intro v
  have hd : f • (d • v) = d • (f • v) := by
    rw [← algebraMap_smul R d v, ← algebraMap_smul R d (f • v), smul_comm]
  change b • (C (M v) - M (C v)) = (2 * ρ) • M v - (2 * b) • N v
  rw [hM, hM, hN, hC, hC, smul_add, hd, add_sub_add_right_eq_sub,
    connection_laplacian_product_rule D nabla hadd hLeibniz f v, smul_sub, ← smul_assoc, hΔ,
    smul_assoc, two_mul b, add_smul, smul_add]

end ClassicalFPP.SectionThree
