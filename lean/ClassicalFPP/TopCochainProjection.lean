import ClassicalFPP.ExteriorTraceDifferential
import ClassicalFPP.RationalCochainCoefficientChange
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section

namespace ClassicalFPP.LieCochain

variable {N V W : Type*} [AddCommGroup N] [Module ℂ N] [FiniteDimensional ℂ N]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- A coefficient map annihilating the Lie action annihilates the
top-degree coboundaries if the bracket action has trace zero. -/
theorem topCochainPostcompose_differential_eq_zero
    (ρ : N →ₗ[ℂ] Module.End ℂ V) (b : N →ₗ[ℂ] N →ₗ[ℂ] N)
    (hsk : ∀ x y, b y x = -b x y) (htrace : ∀ x, LinearMap.trace ℂ N (b x) = 0)
    (n : ℕ) (hn : Module.finrank ℂ N = n + 1)
    (p : V →ₗ[ℂ] W) (hp : ∀ x v, p (ρ x v) = 0) (f : Cochain N V n) :
    p.compAlternatingMap (differential ρ b n f) = 0 := by
  apply AlternatingMap.ext
  intro w
  change p (differential ρ b n f w) = 0
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro φ
  let r := φ.comp p
  let τ := determinantCoefficientAction (E := ℂ) b
  have hr (x : N) (v : V) : r (ρ x v) = τ x (r v) := by
    change φ (p (ρ x v)) = LinearMap.trace ℂ N (b x) • r v
    rw [hp, htrace, map_zero, zero_smul]
  have hd := differential_postcompose ρ τ b hsk r hr n f
  exact AlternatingMap.congr_fun (hd.trans
    (differential_top_trace b hn hsk (r.compAlternatingMap f))) w

end ClassicalFPP.LieCochain
