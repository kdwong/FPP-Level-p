import AlgebraicFPP.FiniteCurve
import AlgebraicFPP.EnvelopingPowers
import LanglandsLean.RepresentationTheory.RealCoveringGroups.InfinitesimalCharacterLieEquiv

/-! Invariance of a matrix coefficient under an automorphism acting
within the compact orbits on a complement. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 680000
set_option maxRecDepth 2700

namespace ClassicalFPP.EnvelopingPowers

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g V : Type*} [LieRing g] [LieAlgebra ℂ g] [AddCommGroup V] [Module ℂ V]
local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ (L := g)
local notation "Umap" => TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ

/-- Differentiation of every power along an adjoint orbit. -/
theorem power_derivative {s : ℝ} {Y : g} {p : ℝ → g}
    (h : FiniteDerivative s p ⁅Y,p s⁆) (n : ℕ) :
    FiniteDerivative s (fun t ↦ ι (p t) ^ n) ⁅ι Y,ι (p s) ^ n⁆ := by
  have hi := h.map (ι).toLinearMap
  simp only [LieHom.coe_toLinearMap,LieHom.map_lie] at hi
  induction n with
  | zero =>
    simp only [pow_zero,Ring.lie_def,mul_one,one_mul,sub_self]
    exact .const s _
  | succ n ih =>
    have hmul (a b : U) : ⁅ι Y,a*b⁆ = a * ⁅ι Y,b⁆ + ⁅ι Y,a⁆ * b := by
      simp only [Ring.lie_def,mul_sub,sub_mul,mul_assoc]
      abel
    simp only [pow_succ,hmul]
    exact ih.bilinear hi (LinearMap.mul ℂ U)

/-- A curve from X to Y whose derivative at each parameter is the
bracket of its value with an element of T, in the order below. -/
def BracketPath (T : Set g) (X Y : g) : Prop :=
  ∃ p : ℝ → g, p 0 = X ∧ p 1 = Y ∧ ∀ s, ∃ Z ∈ T, FiniteDerivative s p ⁅Z,p s⁆

theorem BracketPath.powers {T : Set g} {X Y : g} (h : BracketPath T X Y)
    (F : U →ₗ[ℂ] V) (hc : ∀ Z ∈ T, ∀ u, F ⁅ι Z,u⁆ = 0) (n : ℕ) :
    F (ι X ^ n) = F (ι Y ^ n) := by
  obtain ⟨p,h₀,h₁,hp⟩ := h
  rw [← h₀, ← h₁]
  apply FiniteDerivative.constant (f := fun t ↦ F (ι (p t) ^ n))
  intro s
  obtain ⟨Z,hZ,h⟩ := hp s
  have d := (power_derivative h n).map F
  rw [hc Z hZ] at d
  exact d

variable {I : Type*} [Fintype I]

/-- Let F vanish on products with a factor from T at either end.
If the automorphism preserves T and carries each generator in S along
a path tangent to the adjoint action of T, then F is invariant on the
entire enveloping algebra. -/
theorem invariant (L : Submodule ℤ g) (b : Module.Basis I ℂ g)
    (hb : ∀ i, b i ∈ L) (S T : Set g)
    (hs : ∀ Z ∈ L, ∃ X ∈ S, ∃ Y ∈ T, Z = X + Y)
    (F : U →ₗ[ℂ] V)
    (hr : ∀ Y ∈ T, ∀ u, F (u * ι Y) = 0)
    (hl : ∀ Y ∈ T, ∀ u, F (ι Y * u) = 0)
    (κ : g ≃ₗ⁅ℂ⁆ g) (hk : Set.MapsTo κ T T)
    (hp : ∀ X ∈ S, BracketPath T X (κ X)) (u : U) :
    F (Umap κ u) = F u := by
  have hc (Y) (hY : Y ∈ T) (v) : F ⁅ι Y,v⁆ = 0 := by
    rw [Ring.lie_def,map_sub,hl Y hY,hr Y hY,sub_zero]
  have h := eq_zero_of_powers L b hb S T hs (F.comp (Umap κ).toLinearMap - F)
    (by
      intro Y hY v
      simp only [LinearMap.sub_apply,LinearMap.comp_apply,AlgEquiv.toLinearMap_apply,
        map_mul,TauCeti.UniversalEnvelopingAlgebra.mapEquiv_ι,hr Y hY,hr (κ Y) (hk hY),sub_zero])
    (by
      intro X hX n
      simp only [LinearMap.sub_apply,LinearMap.comp_apply,AlgEquiv.toLinearMap_apply,
        map_pow,TauCeti.UniversalEnvelopingAlgebra.mapEquiv_ι,sub_eq_zero]
      exact ((hp X hX).powers F hc n).symm)
  exact LinearMap.congr_fun (sub_eq_zero.mp h) u

end ClassicalFPP.EnvelopingPowers
