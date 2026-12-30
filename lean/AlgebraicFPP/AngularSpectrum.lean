import AlgebraicFPP.AngularWeights
import AlgebraicFPP.WeightTangent
import AlgebraicFPP.CartanAdjointRoots
import Mathlib.LinearAlgebra.Countable

/-! Simultaneous spectral bounds on all the rational modules
for a compact root generator. -/

noncomputable section
open scoped Classical

namespace ClassicalFPP.OrdinaryInduction.Angular

set_option autoImplicit false
set_option maxHeartbeats 430000

open Module LieAlgebra RationalComodule Langlands.LinearAlgebraicGroups
open scoped TensorProduct ComplexConjugate
attribute [local instance 100] LieRing.ofAssociativeRing
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- An operator whose adjoint is proportional to itself is semisimple
for a positive form. -/
theorem eigenspaces_of_proportional_adjoint
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hb : ∀ v, v ≠ 0 → 0 < (b v v).re)
    (A : End ℂ V) (c : ℂ) (hA : ∀ v w, b (A v) w = c * b v (A w)) :
    (⨆ a : ℂ, A.eigenspace a) = ⊤ := by
  apply top_unique
  rw [← A.iSup_maxGenEigenspace_eq_top]
  refine iSup_le fun a v hv ↦ ?_
  apply le_iSup (fun a : ℂ ↦ A.eigenspace a) a
  rw [End.mem_eigenspace_iff]
  let T := A - a • (1 : End ℂ V)
  suffices h : T v = 0 by exact sub_eq_zero.mp h
  obtain ⟨n, hn⟩ := (End.mem_maxGenEigenspace _ _ _).mp hv
  change (T ^ n) v = 0 at hn
  clear hv
  induction n generalizing v with
  | zero =>
    have h : v = 0 := by simpa only [pow_zero, End.one_apply] using hn
    rw [h, map_zero]
  | succ n ih =>
    have hz : T (T v) = 0 := ih (v := T v) (by simpa only [pow_succ, End.mul_apply] using hn)
    by_contra hnz
    have he : A (T v) = a • T v := sub_eq_zero.mp hz
    have hd : b (T v) (T v) ≠ 0 := fun h ↦ (hb _ hnz).ne' (by rw [h, Complex.zero_re])
    have hc : conj a = c * a := by
      have h := hA (T v) (T v)
      rw [he, map_smulₛₗ, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul,
        ← mul_assoc] at h
      exact mul_right_cancel₀ hd h
    have hv' : A v = T v + a • v := (sub_add_cancel (A v) (a • v)).symm
    have h := hA v (T v)
    rw [hv', he, map_add, LinearMap.add_apply, map_smulₛₗ, LinearMap.smul_apply,
      map_smul, smul_eq_mul, smul_eq_mul, hc, mul_assoc] at h
    exact hd (add_eq_right.mp h)

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] (P : CartanPair A g) [P.pairCoordinates.Presentation]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
local notation "G" => ℂ ⊗[ℝ] g
local notation "B" => ℂ ⊗[ℝ] A

omit [P.pairCoordinates.Presentation] [Algebra.FiniteType ℂ (B)] in
private theorem faithful_adjoint :
    letI := P.adjoint
    Function.Injective (lieAction («B» := (B)) (G)) := by
  letI := P.adjoint
  intro y z he
  apply P.injective_inclusion
  apply sub_eq_zero.mp
  have hc : P.inclusion y - P.inclusion z ∈ LieAlgebra.center ℂ (G) := by
    refine (LieModule.mem_maxTrivSubmodule ℂ (G) (G) _).mpr fun v ↦ ?_
    have hv := LinearMap.congr_fun he v
    rw [lieAction_apply, lieAction_apply, P.adjoint_differential, P.adjoint_differential] at hv
    rw [lie_sub, ← lie_skew v (P.inclusion y), ← lie_skew v (P.inclusion z), hv, sub_self]
  rwa [LieAlgebra.center_eq_bot (R := ℂ) (L := G), LieSubmodule.mem_bot] at hc

/-- A single countable set bounds the possible eigenvalues on
every algebraic module, independently of its inducing parameter. -/
theorem simultaneous_weights (L : G) (hk : L ∈ P.k)
    (hn : ∃ c : ℂ, P.compactAdjoint L = c • L) :
    ∃ D : Set ℂ, D.Countable ∧ ∀ X : Representations.{0} P.pairCoordinates,
      Weights (X.action L) D := by
  obtain ⟨c,hc⟩ := hn
  have hA : (⨆ a : ℂ, (ad ℂ (G) L).eigenspace a) = ⊤ := by
    apply eigenspaces_of_proportional_adjoint P.cartanHermitianForm
      P.cartanHermitianForm_positive _ c
    intro x y
    change P.cartanHermitianForm ⁅L,x⁆ y = c * P.cartanHermitianForm x ⁅L,y⁆
    rw [P.compactAdjoint_ad, hc, smul_lie c L y, map_smul, smul_eq_mul]
  have hm : L ∈ P.inclusion.range := by rw [P.range_eq_fixed]; exact hk
  obtain ⟨T,hT⟩ := hm
  change P.inclusion T = L at hT
  subst L
  obtain ⟨W,hw,hs⟩ := WeightLattice.tangent_support T
  letI : Module.Finite ℤ W := Module.Finite.of_fg hw
  refine ⟨(W : Set ℂ), Set.countable_coe_iff.mp (Finsupp.Countable.of_moduleFinite (R := ℤ)
    (M := ↥W)), fun X ↦ ?_⟩
  letI := P.adjoint
  letI := X.coaction
  have he : lieAction (G) T = ad ℂ (G) (P.inclusion T) :=
    LinearMap.ext (fun v ↦ P.adjoint_differential T v)
  have hX : X.action (P.inclusion T) = lieAction X.V T := X.differential T
  rw [hX]
  refine ⟨tangent_eigenspaces_span_of_detecting_representation (faithful_adjoint P) T
    (by rw [he]; exact hA), ?_⟩
  exact fun _ _ hv h₀ ↦ WeightLattice.degree_mem T hs h₀ hv

end ClassicalFPP.OrdinaryInduction.Angular
