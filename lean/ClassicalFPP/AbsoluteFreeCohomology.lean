import ClassicalFPP.AbsoluteCochainDuality
import ClassicalFPP.AbsoluteEnvelopingHomology

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP.LieCochain

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g V : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  [AddCommGroup V] [Module ℂ V] [Module (UniversalEnvelopingAlgebra ℂ g) V]
  [IsScalarTower ℂ (UniversalEnvelopingAlgebra ℂ g) V]

private abbrev adjointBracket : g →ₗ[ℂ] g →ₗ[ℂ] g := (LieAlgebra.ad ℂ g).toLinearMap
private abbrev envelopingAction :
    g →ₗ[ℂ] Module.End ℂ V :=
  (Algebra.lsmul ℂ ℂ V).toLinearMap.comp (UniversalEnvelopingAlgebra.ι ℂ).toLinearMap

local notation "b" => adjointBracket (g := g)
local notation "ρ" => envelopingAction (g := g) (V := V)
local notation "m" => Module.finrank ℂ g

local instance absoluteCohomologyChainsAddCommGroup (n : ℕ) :
    AddCommGroup (Chains g V n) := TensorProduct.addCommGroup

omit [FiniteDimensional ℂ g] in
private theorem traceTwist_eq (htrace : ∀ x : g, LinearMap.trace ℂ g (b x) = 0) :
    ρ - determinantCoefficientAction (E := V) b = ρ := by
  have h : determinantCoefficientAction (E := V) b = 0 := by
    apply LinearMap.ext
    intro x
    simp only [determinantCoefficientAction, LinearMap.comp_apply, htrace x, map_zero,
      LinearMap.zero_apply]
  rw [h, sub_zero]

private theorem exists_absoluteVolume :
    ∃ Ω : ExteriorAlgebra ℂ g →ₗ[ℂ] ℂ, Ω.comp (⋀[ℂ]^m g).subtype ≠ 0 := by
  let W := ⋀[ℂ]^m g
  let _ : FiniteDimensional ℂ W := Module.Finite.of_basis ((Module.finBasis ℂ g).exteriorPower m)
  have hpos : 0 < Module.finrank ℂ (Module.Dual ℂ W) := by
    change 0 < Module.finrank ℂ (Module.Dual ℂ (⋀[ℂ]^m g))
    rw [Subspace.dual_finrank_eq, exteriorPower.finrank_eq, Nat.choose_self]
    decide
  obtain ⟨ω, hω⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  let Ω := ω.comp W.subtype.leftInverse
  refine ⟨Ω, fun h ↦ hω ?_⟩
  apply LinearMap.ext
  intro x
  have hx : Ω (W.subtype x) = 0 := LinearMap.congr_fun h x
  change ω (W.subtype.leftInverse (W.subtype x)) = 0 at hx
  rwa [LinearMap.leftInverse_apply_of_inj W.ker_subtype] at hx

variable (Ω : ExteriorAlgebra ℂ g →ₗ[ℂ] ℂ)
  (hΩ : Ω.comp (⋀[ℂ]^(Module.finrank ℂ g) g).subtype ≠ 0)
  (htrace : ∀ x : g, LinearMap.trace ℂ g (adjointBracket x) = 0)

local notation "L" => volumeChainMap (U := V) Ω

include hΩ in
omit [Module (UniversalEnvelopingAlgebra ℂ g) V] [IsScalarTower ℂ (UniversalEnvelopingAlgebra ℂ g) V] in
private theorem volumeChain_bijective {j k : ℕ} (h : m = j + k) :
    Function.Bijective (L j k) :=
  volumeChainMap_bijective Ω h (h ▸ hΩ)

include htrace in
private theorem volumeChain_boundary {j k : ℕ} (h : m = j + 1 + k)
    (v : Chains g V (j + 1)) :
    L j (k + 1) (boundary ρ b j v) =
      (-1 : ℂ) ^ (j + 1) • differential ρ b k (L (j + 1) k v) := by
  have he := volumeChainMap_boundary Ω ρ b (fun x y ↦ (lie_skew y x).symm) h v
  rw [traceTwist_eq htrace] at he
  exact he

include htrace in
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A trace-zero finite-dimensional Lie algebra has vanishing cohomology in
positive degrees below the top degree with free enveloping coefficients. -/
theorem absoluteCochain_exact_of_free [Module.Free (UniversalEnvelopingAlgebra ℂ g) V]
    (n : ℕ) (hn : n + 1 < m) :
    Function.Exact (differential ρ b n) (differential ρ b (n + 1)) := by
  obtain ⟨Ω, hΩ⟩ := exists_absoluteVolume (g := g)
  let j := m - (n + 2)
  have h₁ : m = j + 1 + (n + 1) := by omega
  have h₂ : m = j + 1 + 1 + n := by omega
  have h₀ : m = j + (n + 1 + 1) := by omega
  intro u
  constructor
  · intro hu
    obtain ⟨v, rfl⟩ := (volumeChain_bijective (V := V) Ω hΩ h₁).2 u
    have hv : boundary ρ b j v = 0 := by
      apply (volumeChain_bijective (V := V) Ω hΩ h₀).1
      rw [volumeChain_boundary Ω htrace h₁, hu, smul_zero, map_zero]
    obtain ⟨w, rfl⟩ := (absoluteBoundary_exact_of_free j v).mp hv
    refine ⟨(-1 : ℂ) ^ (j + 1 + 1) • volumeChainMap (U := V) Ω (j + 1 + 1) n w, ?_⟩
    rw [map_smul]
    exact (volumeChain_boundary Ω htrace h₂ w).symm
  · rintro ⟨v, rfl⟩
    have hρ (x y : g) (w : V) : ρ x (ρ y w) = ρ (b x y) w + ρ y (ρ x w) := by
      let ι : g →ₗ⁅ℂ⁆ UniversalEnvelopingAlgebra ℂ g := UniversalEnvelopingAlgebra.ι ℂ
      change ι x • (ι y • w) = ι ⁅x,y⁆ • w + ι y • (ι x • w)
      rw [← mul_smul, ← mul_smul, LieHom.map_lie, Ring.lie_def, sub_smul, sub_add_cancel]
    exact differential_square_zero ρ b (fun x y ↦ (lie_skew y x).symm)
      hρ (fun x y z ↦ leibniz_lie x y z) n v

include htrace in
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A nonzero trace-zero finite-dimensional Lie algebra has no invariants
in a free enveloping module. -/
theorem absoluteCochain_zero_injective_of_free [Module.Free (UniversalEnvelopingAlgebra ℂ g) V]
    (hm : 0 < m) : Function.Injective (differential ρ b 0) := by
  obtain ⟨Ω, hΩ⟩ := exists_absoluteVolume (g := g)
  let j := m - 1
  have h₁ : m = j + 1 + 0 := by omega
  have h₀ : m = j + (0 + 1) := by omega
  apply (injective_iff_map_eq_zero _).2
  intro u hu
  obtain ⟨v, rfl⟩ := (volumeChain_bijective (V := V) Ω hΩ h₁).2 u
  have hv : boundary ρ b j v = 0 := by
    apply (volumeChain_bijective (V := V) Ω hΩ h₀).1
    rw [volumeChain_boundary Ω htrace h₁, hu, smul_zero, map_zero]
  obtain ⟨w, rfl⟩ := (absoluteBoundary_exact_of_free j v).mp hv
  let _ : FiniteDimensional ℂ (⋀[ℂ]^(j + 2) g) :=
    Module.Finite.of_basis ((Module.finBasis ℂ g).exteriorPower (j + 2))
  let _ : Subsingleton (⋀[ℂ]^(j + 2) g) :=
    (Module.finrank_eq_zero_iff_of_free ℂ _).mp (by
      rw [exteriorPower.finrank_eq, Nat.choose_eq_zero_of_lt (show m < j + 2 by omega)])
  have hw (z : Chains g V (j + 2)) : z = 0 := by
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul x y => rw [Subsingleton.elim x (0 : ⋀[ℂ]^(j + 2) g), TensorProduct.zero_tmul]
    | add x y hx hy => rw [hx, hy, add_zero]
  rw [hw w, map_zero, map_zero]

end ClassicalFPP.LieCochain
