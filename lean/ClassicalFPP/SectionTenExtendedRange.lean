import ClassicalFPP.SectionTenExtendedGrading
import ClassicalFPP.SectionTenProductRho
import ClassicalFPP.ParabolicRhoShift

/-! Extending the inducing parameter by a parameter of the entire second factor. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionTen
open ProductSystem

variable {A B U g h n : Type} [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [CommRing U] [HopfAlgebra ℝ U]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [IsSemisimple ℝ h]
  [LieRing n] [LieAlgebra ℝ n] [FiniteDimensional ℝ n] [IsSemisimple ℝ n]
  {R : CartanPair U n} {P : CartanPair A g} {S : CartanPair B h}

local notation "L" => ℂ ⊗[ℝ] g
local notation "M" => ℂ ⊗[ℝ] h
local notation "N" => ℂ ⊗[ℝ] n


namespace RealFactors
variable [IsKilling ℂ (ℂ ⊗[ℝ] g)] [IsKilling ℂ (ℂ ⊗[ℝ] h)]
  [IsKilling ℂ (ℂ ⊗[ℝ] n)] {I : Type} [CommRing I] [HopfAlgebra ℂ I]
  (F : RealFactors R P S) (Q : ProperThetaStableParabolic P I)
  (D : PositiveCartan (ℂ ⊗[ℝ] h))

local notation "T" => cartan F.e Q.C D
local notation "C₀" => positive F.e Q.C D
local notation "z₀" => grading F.e Q.C D Q.grading 0


variable {J : Type} [CommRing J] [HopfAlgebra ℂ J]
  (f : (ℂ ⊗[ℝ] U) →ₐc[ℂ] J) (hs : Function.Surjective f)
  (hf : RingHom.ker f.toAlgHom.toRingHom =
    rationalStabilizerIdeal R.adjoint.coact (grading F.e Q.C D Q.grading 0).val)

local notation "Q₀" => F.extend Q D f hs hf
local notation "W₀" => join F.e Q.C D


/-- The second factor contributes no roots to the nilradical. -/
theorem extend_rhoU : (Q₀).rhoU = (W₀) (Q.rhoU,0) := by
  classical
  let t (γ : (T).root) := if 0 < (γ.val (z₀)).re then γ.val.toLinear else 0
  let a (α : Q.C.h.root) := if 0 < (α.val Q.grading).re then α.val.toLinear else 0
  let b (_ : D.h.root) : Module.Dual ℂ D.h := 0
  have h₁ (α : Q.C.h.root) : t (roots F.e Q.C D (.inl α)) = (W₀) (a α,0) := by
    change t (left F.e Q.C D α) = _
    dsimp only [t,a]
    rw [on_left]
    split_ifs
    · exact left_linear F.e Q.C D α
    exact (W₀).map_zero.symm
  have h₂ (β : D.h.root) : t (roots F.e Q.C D (.inr β)) = (W₀) (0,b β) := by
    change t (right F.e Q.C D β) = _
    dsimp only [t]
    rw [on_right,Complex.zero_re,if_neg (lt_irrefl _)]
    exact (W₀).map_zero.symm
  have hsum := sum_of_sum_equiv (roots F.e Q.C D) (W₀).toLinearMap t a b h₁ h₂
  simp only [ProperThetaStableParabolic.rhoU,Finset.sum_filter]
  change (1 / 2 : ℂ) • (∑ γ, t γ) = (W₀) ((1 / 2 : ℂ) • (∑ α, a α),0)
  rw [hsum]
  change (1 / 2 : ℂ) • ((W₀) (∑ α, a α,∑ β, b β)) = _
  rw [← map_smul]
  simp [b]

/-- Half-sum of the positive Levi roots in both factors. -/
theorem extend_rhoL : (Q₀).rhoL = (W₀) (Q.rhoL,D.rho) := by
  let u : Module.Dual ℂ (T) := (Q₀).rhoU
  let l : Module.Dual ℂ (T) := (Q₀).rhoL
  suffices he : l + u = (W₀) (Q.rhoL,D.rho) + u from add_right_cancel he
  have he : l + u = (C₀).rho := (Q₀).rho_eq_rhoL_add_rhoU.symm
  have hu : u = (W₀) (Q.rhoU,0) := F.extend_rhoU Q D f hs hf
  rw [he,hu,ProductSystem.rho,← map_add]
  simp [Q.rho_eq_rhoL_add_rhoU]

/-- The shifted coroot evaluations are exactly those of the first
parabolic, with no contribution from the second parameter. -/
theorem extend_pair (μ : Module.Dual ℂ Q.C.h) (ν : Module.Dual ℂ D.h)
    (γ : (Q₀).RadicalRoot) : ∃ α : Q.RadicalRoot,
    (Q₀).shiftedPairing ((W₀) (μ,ν)) γ = Q.shiftedPairing μ α := by
  obtain ⟨γ,hγ⟩ := γ
  rcases alternatives F.e Q.C D γ with ⟨α,rfl⟩|⟨β,rfl⟩
  · have ha : 0 < (α.val Q.grading).re := by
      rw [← F.on_left Q D α]
      exact hγ
    refine ⟨⟨α,ha⟩,?_⟩
    unfold ProperThetaStableParabolic.shiftedPairing
    rw [extend_rhoU]
    change (((W₀) (μ,ν) + (W₀) (Q.rhoU,0)) ((C₀).rootSystem.coroot (left F.e Q.C D α))).re = _
    rw [← map_add]
    change ((W₀) (μ + Q.rhoU,ν + 0) ((C₀).rootSystem.coroot (left F.e Q.C D α))).re = _
    rw [join_apply,left_coroot,map_zero,add_zero]
  change 0 < ((right F.e Q.C D β).val (z₀)).re at hγ
  rw [on_right,Complex.zero_re] at hγ
  exact (lt_irrefl _ hγ).elim

theorem extend_range (μ : Module.Dual ℂ Q.C.h) (ν : Module.Dual ℂ D.h)
    (h : ∀ α, 0 ≤ Q.shiftedPairing μ α) :
    ∀ γ, 0 ≤ (Q₀).shiftedPairing ((W₀) (μ,ν)) γ := by
  intro γ
  obtain ⟨α,he⟩ := F.extend_pair Q D f hs hf μ ν γ
  exact (h α).trans_eq he.symm

end RealFactors
end ClassicalFPP.SectionTen
