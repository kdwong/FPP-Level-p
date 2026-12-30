import AlgebraicFPP.LeftGradeInduction
import AlgebraicFPP.LeftCentralPolynomial
import AlgebraicFPP.LeftLeviObstruction

/-! A lowest-grade submodule generates normalized coinduction
in the weakly good range. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct BigOperators

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe a g w

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  {V : Type w} [AddCommGroup V] [Module ℂ V] (σ : Q.l →ₗ⁅ℂ⁆ Module.End ℂ V)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "Umap" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "lift" => UniversalEnvelopingAlgebra.lift ℂ
local notation "Z" => Subalgebra.center ℂ
local notation "j" => LieSubalgebra.inclusion Q.cartan_le_levi

variable {M : Type w} [AddCommGroup M] [Module ℂ M]
  (ρ : (ℂ ⊗[ℝ] g₀) →ₗ⁅ℂ⁆ Module.End ℂ M) (ε : M →ₗ[ℂ] V)

/-- Evaluation on nonempty products of length at most n. -/
def nonconstantEvaluation (n : ℕ) : M →ₗ[ℂ] Q.oppositeProducts n →ₗ[ℂ] V where
  toFun m := ε.comp (((lift ρ).toLinearMap.comp (Q.oppositeProducts n).subtype).flip m)
  map_add' v w := by
    apply LinearMap.ext
    intro y
    change ε (lift ρ (y : U 𝔤) (v + w)) = ε (lift ρ (y : U 𝔤) v) + ε (lift ρ (y : U 𝔤) w)
    rw [map_add, map_add]
  map_smul' c v := by
    apply LinearMap.ext
    intro y
    change ε (lift ρ (y : U 𝔤) (c • v)) = c • ε (lift ρ (y : U 𝔤) v)
    rw [map_smul, map_smul]

private theorem nonconstantEvaluation_covariant
    (hε : ∀ (x : Q.l) (v : M), ε (ρ (x : 𝔤) v) = σ x (ε v))
    (n : ℕ) (x : Q.l) (v : M) (y : Q.oppositeProducts n) :
    Q.nonconstantEvaluation ρ ε n (ρ (x : 𝔤) v) y =
      σ x (Q.nonconstantEvaluation ρ ε n v y) -
        Q.nonconstantEvaluation ρ ε n v (Q.oppositeProductsAction n x y) := by
  change ε (lift ρ (y : U 𝔤) (ρ (x : 𝔤) v)) =
    σ x (ε (lift ρ (y : U 𝔤) v)) - ε (lift ρ ⁅ι (x : 𝔤), (y : U 𝔤)⁆ v)
  rw [← hε, Ring.lie_def, map_sub, LinearMap.sub_apply, map_mul, map_mul,
    Module.End.mul_apply, Module.End.mul_apply, UniversalEnvelopingAlgebra.lift_ι_apply,
    map_sub, sub_sub_cancel]

set_option maxHeartbeats 1200000 in
/-- In the weakly good range, a nonzero quotient with no lowest-grade
vectors would give a primitive class of higher grade. Its central character
is excluded by the weights of the duals of the opposite nilradical products. -/
theorem eq_top_of_weaklyGood_evaluation
    (lam : Module.Dual ℂ Q.C.h) (hgood : InWeaklyGoodRange (Q.shiftedPairing lam))
    (p : Z (U Q.l) →ₐ[ℂ] U Q.C.h)
    (hp : ∀ z : Z (U Q.l), (z : U Q.l) - Umap j (p z) ∈ Submodule.span ℂ
      {u : U Q.l | ∃ (x : Q.leviPositiveRootSubalgebra) (v : U Q.l), u = ι (x : Q.l) * v})
    (hχ : HasInfinitesimalCharacter σ ((cartanEnvelopingEvaluation
      ((lam + (2 : ℂ) • Q.rhoU) + Q.rhoL)).comp p))
    (hX : HasInfinitesimalCharacter ρ (Q.C.centralCharacter (lam + Q.rhoU)))
    (hε : ∀ (x : Q.l) (v : M), ε (ρ (x : 𝔤) v) = σ x (ε v))
    (s : ℂ) (hs : ∀ v, σ Q.gradingInLevi v = s • v)
    (W : Submodule ℂ M) (hW : ∀ x : 𝔤, ∀ v ∈ W, ρ x v ∈ W)
    (hspan : (⨆ z : ℂ, (ρ (Q.grading : 𝔤)).eigenspace z) = ⊤)
    (hsmall : ∀ (z : ℂ) (v : M), ρ (Q.grading : 𝔤) v = z • v → z.re ≤ s.re →
      v ∈ W ∧ (ε v = 0 → v = 0))
    (hsep : ∀ v : M, ε v = 0 → (∀ x : Q.oppositeRadical, ρ (x : 𝔤) v = 0) → v = 0) :
    W = ⊤ := by
  refine Q.eq_top_of_graded_evaluation ρ ε s W hspan hsmall hsep ?_
  intro n z hz separate v hv hprimitive
  obtain ⟨u, a, ha, hzero⟩ := Q.exists_evaluation_annihilator σ (ρ.comp Q.l.incl)
    lam hgood p hp hχ n (Q.nonconstantEvaluation ρ ε n)
    (Q.nonconstantEvaluation_covariant σ ρ ε hε n)
  let w := (Polynomial.aeval (lift (ρ.comp Q.l.incl) (ParabolicPBW.centralProjection Q u).val) a) v
  have hw : ρ (Q.grading : 𝔤) w = z • w :=
    Q.grading_central_polynomial ρ (ParabolicPBW.centralProjection Q u) a z v hv
  have hwε : ε w = 0 := by
    by_contra hn
    have h : z • ε w = s • ε w :=
      (ε.map_smul z w).symm.trans ((congrArg ε hw.symm).trans
        ((hε Q.gradingInLevi w).trans (hs _)))
    exact (ne_of_gt hz) (congrArg Complex.re (smul_left_injective ℂ hn h))
  have hw₀ : w = 0 := separate w hw hwε (fun y ↦ LinearMap.congr_fun (hzero v) y)
  have h := Q.centralProjection_on_class ρ W hW _ hX v hprimitive u a
  change a.eval (Q.C.centralCharacter (lam + Q.rhoU) u) • v - w ∈ W at h
  rw [hw₀, sub_zero] at h
  exact (W.smul_mem_iff ha).mp h

end ClassicalFPP.ProperThetaStableParabolic
