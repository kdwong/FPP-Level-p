import AlgebraicFPP.MixedCompactPoints
import AlgebraicFPP.CompactConjugation
import AlgebraicFPP.CompactRealization
import ClassicalFPP.PairHermitianTranspose

/-! Duality between the two ordinary inductions at opposite parameters. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open ClassicalFPP.Representations ClassicalFPP.RationalComodule WithConv
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.ABPTV

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P : CartanPair A₀ g₀} [R : P.pairCoordinates.Presentation]

open ClassicalFPP.SectionSeven

variable (hr : P.AdjointDefinedOverReal) (h : CartanEquivariant P)
  (K : CompactRealization A₀) (X S : Representations.{0} P.pairCoordinates)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "κ" => compactConjugation hr h
local notation "D" => fun Y ↦ restrictedHermitianDual Y (κ) R.separates P.preservesBracket
local notation "ev" => fun Y ↦ restrictedHermitianEvaluation Y (κ) R.separates P.preservesBracket
local notation "kpt" => K.complexPoints

/-- A sesquilinear pairing invariant under the compact real points and
the compact real form of the Lie algebra represents an algebraic map
to the restricted dual. The two modules need not be admissible. -/
theorem exists_map_of_compact_mixed_pairing
    (b : X.V →ₗ⋆[ℂ] S.V →ₗ[ℂ] ℂ)
    (hk : ∀ k v w, b (atPoint ((kpt) k).ofConv X.coaction v)
      (atPoint ((kpt) k).ofConv S.coaction w) = b v w)
    (hl : ∀ (x : g₀) v w, b (X.action (1 ⊗ₜ[ℝ] P.theta x) v) w +
      b v (S.action (1 ⊗ₜ[ℝ] x) w) = 0) :
    ∃ f : S ⟶ D X, ∀ v w, ev X (linearMap f w) v = b v w := by
  have hfix (k : K.K) : (κ).coordinate.point ((kpt) k) = (kpt) k :=
    complexificationConjugation_fixed_realPoint (K.point k).ofConv
  have he := mixed_at_complexPoints_of_fixedPoints (κ).coordinate X.coaction S.coaction b
    (kpt) K.separating hfix hk
  have heq (p : WithConv ((A) →ₐ[ℂ] ℂ)) (w : S.V) (v : X.V) :
      b.flip (atPoint p.ofConv S.coaction w) v =
        b.flip w (atPoint ((κ).coordinate.point p⁻¹).ofConv X.coaction v) := by
    have h' := he p (atPoint ((κ).coordinate.point p⁻¹).ofConv X.coaction v) w
    rw [(κ).coordinate.point_inv, ← atPoint_convMul, mul_inv_cancel, atPoint_convOne] at h'
    rw [(κ).coordinate.point_inv]
    exact h'
  letI := S.coaction
  letI := (D X).coaction
  let F := restrictedHermitianLift X (κ) R.separates S.coaction P.preservesBracket b.flip heq
  have hF (v w) : ev X (F.toLinearMap w) v = b v w :=
    restrictedHermitianLift_evaluation X (κ) R.separates S.coaction P.preservesBracket b.flip heq w v
  refine ⟨ofMap (X := S) (Y := D X) F.toLinearMap ⟨?_, F.map_coact.symm⟩, hF⟩
  intro z w
  change F.toLinearMap (S.action z w) = (D X).action z (F.toLinearMap w)
  have hreal (x : g₀) :
      F.toLinearMap (S.action (1 ⊗ₜ[ℝ] x) w) =
        (D X).action (1 ⊗ₜ[ℝ] x) (F.toLinearMap w) := by
    apply restrictedHermitianEvaluation_injective X (κ) R.separates P.preservesBracket
    apply LinearMap.ext
    intro v
    rw [restrictedHermitianDual_action_apply, compactConjugation_lie_real, hF, hF]
    exact eq_neg_of_add_eq_zero_right (hl x v w)
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul c x =>
    have hc : c ⊗ₜ[ℝ] x = c • ((1 : ℂ) ⊗ₜ[ℝ] x) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hc, map_smul, map_smul, LinearMap.smul_apply, map_smul, hreal, LinearMap.smul_apply]

/-- A mixed pairing of the two ordinary modules at opposite parameters
whose left radical vanishes embeds the Cartan twist of the first into
the dual of the second for the compact real form. -/
theorem exists_compactDual_injection_of_mixed_pairing
    (b : X.V →ₗ⋆[ℂ] S.V →ₗ[ℂ] ℂ) (hb : b.SeparatingLeft)
    (hk : ∀ k v w, b (atPoint ((kpt) k).ofConv X.coaction v)
      (atPoint ((kpt) k).ofConv S.coaction w) = b v w)
    (hl : ∀ (x : g₀) v w, b (X.action (1 ⊗ₜ[ℝ] x) v) w +
      b v (S.action (1 ⊗ₜ[ℝ] x) w) = 0) :
    ∃ j : twisted h X ⟶ D S, Function.Injective (linearMap j) ∧
      ∀ v w, ev S (linearMap j v) w = conj (b v w) := by
  obtain ⟨f, hf⟩ := exists_map_of_compact_mixed_pairing hr h K (twisted h X) S b
    (by
      unfold twisted
      rw [inflate_coaction]
      exact hk)
    (by
      intro x v w
      change b (X.action (complexificationLieEquiv P.theta (1 ⊗ₜ[ℝ] P.theta x)) v) w +
        b v (S.action (1 ⊗ₜ[ℝ] x) w) = 0
      rw [complexificationLieEquiv_tmul, P.isCartan.1]
      exact hl x v w)
  let j := restrictedHermitianTranspose (κ) R.separates P.preservesBracket f
  have hj (v w) : ev S (linearMap j v) w = conj (b v w) := by
    rw [show j = restrictedHermitianTranspose (κ) R.separates P.preservesBracket f from rfl,
      restrictedHermitianTranspose_evaluation, hf]
    rfl
  refine ⟨j, (injective_iff_map_eq_zero (linearMap j)).mpr ?_, hj⟩
  intro v hv
  apply hb
  intro w
  have he := hj v w
  rw [hv, map_zero, LinearMap.zero_apply] at he
  simpa only [Complex.conj_conj, map_zero] using congrArg (starRingEnd ℂ) he.symm

end ClassicalFPP.ABPTV
