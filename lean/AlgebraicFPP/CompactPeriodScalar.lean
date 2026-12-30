import AlgebraicFPP.CompactIntegralPeriod

/-! Testing the integral coset of an arbitrary compact highest weight. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups WithConv
open scoped Classical TensorProduct Real
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace CartanPair
open RationalComodule WeightLattice
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] (P : CartanPair A g)
local notation "B" => ℂ ⊗[ℝ] A
local notation "G" => ℂ ⊗[ℝ] g
local notation "ω₀" => (2 * (Real.pi : ℂ) * Complex.I)

/-- The compact period acts on each irreducible compact type by
the exponential of its highest weight. -/
theorem compactPeriod_scalar (hA : AlgebraicPointsSeparate (B))
    (hc : ∀ z : B, z*z = z → z = 0 ∨ z = 1)
    {D : CompactWeightData P} {τ : CompactType A} {ν : Module.Dual ℂ D.h}
    (hν : D.IsHighestWeight τ ν) (Y : D.h)
    (hs : (⨆ m : ℤ, (ad ℂ (G) Y.val.val).eigenspace (1 * (m : ℂ))) = ⊤)
    (v : Fin τ.dim → ℂ) :
    atPoint (P.compactPeriod Y.val).ofConv τ.action v = Complex.exp (ω₀ * ν Y) • v := by
  let k := P.compactPeriod Y.val
  have he (t) : conjugateTangent k t = t := by
    apply P.injective_inclusion
    exact (P.pairCoordinates.inclusion_conjugateTangent P.preservesBracket P.adjoint_differential
      (LieAlgebra.center_eq_bot (R := ℂ) (L := G)) k t).symm.trans
        (P.compactPeriod_adjoint Y.val hs (P.inclusion t))
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (B)) :=
    Module.Finite.of_injective P.inclusion.toLinearMap P.injective_inclusion
  obtain ⟨z,hz⟩ := scalar_of_conjugate_eq hA hc k he τ.action τ.simple
  obtain ⟨u,hu,hw,_⟩ := hν
  have e : P.compactRationalAction τ.action Y.val u = ν Y • u := hw Y
  have h : z = Complex.exp (ω₀ * ν Y) :=
    smul_left_injective ℂ hu ((hz u).symm.trans (P.compactPeriod_weight _ _ e))
  exact (hz v).trans (congrArg (· • v) h)

/-- Equality on the period detects equality of the two weights
modulo the integers. -/
theorem integral_difference_of_period {a b : ℂ}
    (h : Complex.exp (ω₀ * b) = Complex.exp (ω₀ * a)) :
    ∃ m : ℤ, b = a + 1 * (m : ℂ) := by
  obtain ⟨m,hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have hn : ω₀ ≠ 0 := by
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero (by norm_num) hπ) Complex.I_ne_zero
  refine ⟨m,mul_left_cancel₀ hn ?_⟩
  rw [hm,mul_add,one_mul,mul_comm (ω₀) (m:ℂ)]

end CartanPair

end ClassicalFPP
