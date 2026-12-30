import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCoinductionExactness
import Mathlib.RepresentationTheory.Irreducible

noncomputable section

open Representation Langlands.RealCoveringGroups

namespace ClassicalFPP.CompactSections

variable {M K U Y : Type*} [Group M] [Group K]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Y] [Module ℂ Y]
  (i : M →* K) (μ : Representation ℂ K U) (σ : Representation ℂ M Y)

/-- Inversion writes right-translation coinduction in left compact-section coordinates. -/
def leftSection : coindV i σ →ₗ[ℂ] (K → Y) where
  toFun f k := f.val k⁻¹
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem leftSection_covariant (f : coindV i σ) (k : K) (m : M) :
    leftSection i σ f (k * i m) = σ m⁻¹ (leftSection i σ f k) := by
  change f.val ((k * i m)⁻¹) = σ m⁻¹ (f.val k⁻¹)
  rw [mul_inv_rev, ← map_inv]
  exact f.property m⁻¹ k⁻¹

theorem leftSection_action (g k : K) (f : coindV i σ) :
    leftSection i σ (coind i σ g f) k = leftSection i σ f (g⁻¹ * k) := by
  change f.val (k⁻¹ * g) = f.val ((g⁻¹ * k)⁻¹)
  rw [mul_inv_rev, inv_inv]

/-- The inverse Frobenius map is exactly the section $k\mapsto\phi(\mu(k^{-1})v)$. -/
theorem leftSection_lift (φ : IntertwiningMap (μ.comp i) σ) (v : U) (k : K) :
    leftSection i σ ((coinducedIntertwiningEquiv i μ σ).symm φ v) k = φ (μ k⁻¹ v) := rfl

/-- Evaluation at the identity determines an entire compact intertwining map. -/
theorem intertwiner_eq_of_evaluation {f g : IntertwiningMap μ (coind i σ)}
    (h : ∀ v, (f v).val 1 = (g v).val 1) : f = g := by
  apply (coinducedIntertwiningEquiv i μ σ).injective
  apply IntertwiningMap.ext
  apply LinearMap.ext
  exact h

/-- For irreducible source restriction and fibre, an occurring compact type supplies its evaluation isomorphism. -/
def fibreEquivOfOccurrence [IsIrreducible (μ.comp i)] [IsIrreducible σ]
    (T : IntertwiningMap μ (coind i σ)) (hT : T ≠ 0) : Representation.Equiv (μ.comp i) σ := by
  let f := coinducedIntertwiningEquiv i μ σ T
  have hf : f ≠ 0 := by
    intro h
    apply hT
    exact (coinducedIntertwiningEquiv i μ σ).injective (h.trans (map_zero _).symm)
  exact f.ofBijective ((IsIrreducible.bijective_or_eq_zero f).resolve_right hf)

@[simp] theorem fibreEquivOfOccurrence_apply [IsIrreducible (μ.comp i)] [IsIrreducible σ]
    (T : IntertwiningMap μ (coind i σ)) (hT : T ≠ 0) (v : U) :
    fibreEquivOfOccurrence i μ σ T hT v = (T v).val 1 := rfl

end ClassicalFPP.CompactSections
