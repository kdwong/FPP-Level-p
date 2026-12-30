import ClassicalFPP.RationalStabilizerIdeal
import ClassicalFPP.ParabolicCoordinateConjugation
import Batteries.Tactic.OpenPrivate

/-! Descent of the real form to the stabilizer of a real element. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 660000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.CompactMultiplicity
open RationalComodule
open private coefficient
  conjugateFunctional
  coefficient_conjugate
  from ClassicalFPP.ParabolicCoordinateConjugation
open ProperThetaStableParabolic

variable {A₀ B : Type} {g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀


local notation "κ" => realLieConjugation g₀
local notation "γ" => CoordinateConjugation.complexification A₀

variable {P : CartanPair A₀ g₀} (hP : P.AdjointDefinedOverReal)
    (S : g₀) (r : (ℂ ⊗[ℝ] A₀) →ₐc[ℂ] B)

local notation "H" => ((1 : ℂ) ⊗ₜ[ℝ] S)
local notation "t" => (P.adjoint.coact H - H ⊗ₜ[ℂ] (1 : A))
local notation "T" => TensorProduct.congr κ (CoordinateConjugation.equiv γ)

include hP in
/-- The ideal defining the stabilizer of a real point for the
adjoint representation is invariant under conjugation. -/
theorem real_stabilizer_kernel
    (hr : RingHom.ker (r.toAlgHom.toRingHom : (ℂ ⊗[ℝ] A₀) →+* B) = rationalStabilizerIdeal P.adjoint.coact H) :
    ∀ a, r a = 0 → r ((γ).equiv a) = 0 := by
  have hH : κ H = H := by
    change complexificationConjugation g₀ H = H
    rw [complexificationConjugation_tmul, map_one]
  have ht : T t = t := by
    rw [map_sub, ← hP H, TensorProduct.congr_tmul, hH, (γ).map_one]
  intro a ha
  have hm : a ∈ RingHom.ker (r.toAlgHom.toRingHom : (ℂ ⊗[ℝ] A₀) →+* B) := ha
  rw [hr] at hm
  change a ∈ Ideal.span (Set.range fun f : Module.Dual ℂ 𝔤 ↦ coefficient f t) at hm
  clear ha
  induction hm using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨f, rfl⟩ := ha
    rw [coefficient_conjugate, ht]
    have he : coefficient (conjugateFunctional f) t ∈ RingHom.ker (r.toAlgHom.toRingHom : (ℂ ⊗[ℝ] A₀) →+* B) := by
      rw [hr]
      change _ ∈ Ideal.span (Set.range fun f : Module.Dual ℂ 𝔤 ↦ coefficient f t)
      exact Ideal.subset_span ⟨conjugateFunctional f, rfl⟩
    exact he
  | zero => simp
  | add a b _ _ ha hb => rw [(γ).equiv.map_add, map_add (r), ha, hb, add_zero]
  | smul b a _ ha =>
    change r ((γ).equiv (b * a)) = 0
    rw [(γ).map_mul, map_mul (r), ha, mul_zero]


end ClassicalFPP.CompactMultiplicity
