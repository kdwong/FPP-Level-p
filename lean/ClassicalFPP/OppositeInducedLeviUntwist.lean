import ClassicalFPP.UniformOppositePBWDeformation
import ClassicalFPP.ParabolicPolynomialHermitianFamily
import ClassicalFPP.ParabolicDeterminantTwist
import Mathlib.Tactic.NoncommRing

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe a g v
variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ Q.u.incl
local notation "ιℂ" => UniversalEnvelopingAlgebra.ι ℂ

private theorem levi_radical_commutator (x : Q.l) (a : U Q.u) :
    ∃ c : U Q.u, ιℂ (x : 𝔤) * inc a = inc a * ιℂ (x : 𝔤) + inc c := by
  let X := ιℂ (x : 𝔤)
  change ∃ c, X * inc a = inc a * X + inc c
  induction a using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | algebraMap z =>
    exact ⟨0, by rw [map_zero, add_zero, AlgHom.commutes]; exact
      (Algebra.commutes _ _).symm⟩
  | ι z =>
    let c := Q.radicalAction (LieSubalgebra.inclusion Q.levi_le_parabolic x) z
    refine ⟨ιℂ c, ?_⟩
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι, TauCeti.UniversalEnvelopingAlgebra.map_ι]
    change X * ιℂ (z : 𝔤) = ιℂ (z : 𝔤) * X + ιℂ (c : 𝔤)
    have hc : (c : 𝔤) = ⁅(x : 𝔤), (z : 𝔤)⁆ := Q.radical_lie _ _
    rw [hc, LieHom.map_lie, Ring.lie_def]
    change X * ιℂ (z : 𝔤) = ιℂ (z : 𝔤) * X + (X * ιℂ (z : 𝔤) - ιℂ (z : 𝔤) * X)
    abel
  | add a b ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨d, hd⟩ := hb
    refine ⟨c + d, ?_⟩
    simp only [map_add, mul_add, add_mul, hc, hd]
    abel
  | mul a b ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨d, hd⟩ := hb
    refine ⟨a * d + c * b, ?_⟩
    simp only [map_mul, map_add]
    calc
      X * (inc a * inc b) = (inc a * X + inc c) * inc b := by rw [← mul_assoc, hc]
      _ = inc a * (X * inc b) + inc c * inc b := by rw [add_mul, mul_assoc]
      _ = _ := by rw [hd]; noncomm_ring

variable {V : Type v} [AddCommGroup V] [Module ℂ V]
  (σ : Q.l →ₗ⁅ℂ⁆ Module.End ℂ V) (χ : Q.l →ₗ⁅ℂ⁆ ℂ)

local notation "σₜ" => fun t : ℝ ↦ characterTwistAt V σ χ (t : ℂ)
local notation "d" => fun t : ℝ ↦ LieHom.comp (σₜ t) Q.oppositeLeviProjection
local notation "I" => fun t : ℝ ↦ compactLieInducedModule Q.oppositeParabolic (d t)
local notation "j" => fun t : ℝ ↦ compactLieInducedGenerator Q.oppositeParabolic (d t)

/-- In common enveloping coordinates, removing the twisting character from
the restriction to the Levi gives the same Lie action at every real parameter. -/
theorem exists_oppositePBW_leviUntwist :
    ∃ E : ∀ t : ℝ, (U Q.u ⊗[ℂ] V) ≃ₗ[ℂ] I t,
      (∀ t a v, E t (a ⊗ₜ[ℂ] v) = inc a • j t v) ∧
      ∀ (t : ℝ) (x : Q.l) (z : U Q.u ⊗[ℂ] V),
        (E t).symm (ιℂ (x : 𝔤) • E t z) =
          (E 0).symm (ιℂ (x : 𝔤) • E 0 z) + ((t : ℂ) * χ x) • z := by
  classical
  obtain ⟨J, o, b, L, hL, _⟩ := Q.exists_uniformOppositePBWCoordinates (σₜ)
  let : LinearOrder J := o
  let K := TensorProduct.equivFinsuppOfBasisLeft (N := V) b.pbwBasis
  let E (t : ℝ) : (U Q.u ⊗[ℂ] V) ≃ₗ[ℂ] I t := K.trans (L t).symm
  have hE (t : ℝ) (a : U Q.u) (v : V) : E t (a ⊗ₜ[ℂ] v) = inc a • j t v := by
    let F := (E t).toLinearMap.comp ((TensorProduct.mk ℂ (U Q.u) V).flip v)
    let G := (LinearMap.applyₗ (R := ℂ) (j t v)).comp
      ((Algebra.lsmul ℂ ℂ (I t)).toLinearMap.comp (inc).toLinearMap)
    have hFG : F = G := by
      apply b.pbwBasis.ext
      intro α
      change (L t).symm (K (b.pbwBasis α ⊗ₜ[ℂ] v)) = inc (b.pbwBasis α) • j t v
      apply (L t).injective
      rw [LinearEquiv.apply_symm_apply]
      have hK : K (b.pbwBasis α ⊗ₜ[ℂ] v) = Finsupp.single α v := by
        simp [K, Finsupp.mapRange_single]
      rw [hK, Module.Basis.pbwBasis_apply, map_pbwMonomial]
      exact (hL t α v).symm
    exact LinearMap.congr_fun hFG a
  refine ⟨E, hE, fun t x z ↦ ?_⟩
  have hle : Q.l ≤ Q.oppositeParabolic :=
    show Q.l.toSubmodule ≤ Q.l.toSubmodule ⊔ Q.oppositeRadical.toSubmodule from le_sup_left
  let x' := LieSubalgebra.inclusion hle x
  have hx' : Q.oppositeLeviProjection x' = x :=
    Q.oppositeLeviProjection_apply x' x 0 (by simp [x'])
  have hj (s : ℝ) (v : V) : ιℂ (x : 𝔤) • j s v = j s (σₜ s x v) := by
    have h := compactLieInducedGenerator_intertwines Q.oppositeParabolic (d s) x' v
    change ιℂ (x : 𝔤) • j s v = j s (σₜ s (Q.oppositeLeviProjection x') v) at h
    simpa only [hx'] using h
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, smul_add, hu, hv]; abel
  | tmul a v =>
    obtain ⟨c, hc⟩ := Q.levi_radical_commutator x a
    have h (s : ℝ) :
        (E s).symm (ιℂ (x : 𝔤) • E s (a ⊗ₜ[ℂ] v)) =
          a ⊗ₜ[ℂ] (σₜ s x v) + c ⊗ₜ[ℂ] v := by
      apply (E s).injective
      simp only [LinearEquiv.apply_symm_apply, map_add, hE]
      rw [← mul_smul, hc, add_smul, mul_smul, hj]
    rw [h t, h 0, characterTwistAt_apply, characterTwistAt_apply, Complex.ofReal_zero,
      zero_mul, zero_smul, add_zero, TensorProduct.tmul_add, TensorProduct.tmul_smul]
    abel

end ClassicalFPP.ProperThetaStableParabolic
