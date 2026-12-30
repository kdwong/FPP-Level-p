import ClassicalFPP.SectionSixSplitAxes

/-! The split differential of the moving character on the whole Lie algebra. -/

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped ComplexConjugate
open OrdinaryInduction LieAlgebra SectionFour
set_option quotPrecheck false
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "o" => (⟨0, Set.mem_Ici.mpr (le_refl (0 : ℝ))⟩ : Ray)
local notation "oneRay" => (⟨1, Set.mem_Ici.mpr (zero_le_one (α := ℝ))⟩ : Ray)
variable {A B g₀ l K : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [LieRing l] [LieAlgebra ℂ l] [Group K]
  {P : CartanPair A g₀} [P.pairCoordinates.Presentation] {M : GKCoordinates B l} [M.Presentation]
  (N : NormalizedData P.pairCoordinates M) (Z : Representations.{0} M)
  (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "p" => N.parabolicData.parabolic
local notation "θ" => complexificationLieEquiv P.theta
local notation "r₀" => N.parabolicData.compact.coordinate
local notation "proj₀" => N.parabolicData.projection
variable {a : Type} [AddCommGroup a] [Module ℂ a] (S : SplitData N a)

namespace IntegralDatum
variable {R : IntegralDatum} {I : Finset (Fin R.f)}
  (E : R.SplitCoordinates a)
local notation "B₀" => P.cartanHermitianForm
local notation "ν₀" => R.parameterAt E R.x
local notation "ξ₀" => R.lineDirection E I
local notation "family" => ordinaryRay N Z (splitLine N S (ν₀) (ξ₀))

namespace SplitAxes
variable {N S E} (D : SplitAxes N S E)

/-- Riesz coefficients on the moving real axes. -/
def coefficient (I : Finset (Fin R.f)) (i : Fin R.f) : ℂ :=
  if i ∈ I then conj (D.lengthSq i)⁻¹ else 0

theorem nonzero (hne : ∀ i, D.vector i ≠ 0) (i : Fin R.f) (hi : i ∈ I) : D.coefficient I i ≠ 0 := by
  simp [coefficient, hi, D.lengthSq_ne_zero i (hne i)]

omit [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] in
theorem fixed (i : Fin R.f) (hi : i ∉ I) : D.coefficient I i = 0 := if_neg hi

def covector (I : Finset (Fin R.f)) : Module.Dual ℂ 𝔤 :=
  ∑ i ∈ I, (D.lengthSq i)⁻¹ • (B₀) (D.vector i)

omit [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] in
theorem covector_apply (I : Finset (Fin R.f)) (x : 𝔤) :
    D.covector I x = ∑ i ∈ I, (D.lengthSq i)⁻¹ * (B₀) (D.vector i) x := by
  simp only [covector, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

omit [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] in
theorem covector_sum (I : Finset (Fin R.f)) (x : 𝔤) :
    D.covector I x = ∑ i, conj (D.coefficient I i) * (B₀) ((1 : ℂ) ⊗ₜ[ℝ] D.axis i) x := by
  rw [covector_apply, ← Finset.sum_subset (Finset.subset_univ I) (f := fun i ↦
    conj (D.coefficient I i) * (B₀) ((1 : ℂ) ⊗ₜ[ℝ] D.axis i) x)
    (fun i _ hi ↦ by rw [D.fixed i hi, map_zero, zero_mul])]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp [coefficient, hi, vector]

omit [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] in
theorem pairing_real (i : Fin R.f) (x : 𝔤) :
    (B₀) (D.vector i) (complexificationConjugation g₀ x) =
      conj ((B₀) (D.vector i) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul c x =>
    change complexifiedHermitianForm (cartanForm P.theta) ((1 : ℂ) ⊗ₜ[ℝ] D.axis i)
      (complexificationConjugation g₀ (c ⊗ₜ[ℝ] x)) =
      conj (complexifiedHermitianForm (cartanForm P.theta) ((1 : ℂ) ⊗ₜ[ℝ] D.axis i)
        (c ⊗ₜ[ℝ] x))
    simp [complexificationConjugation_tmul, complexifiedHermitianForm_tmul]

omit [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] in
theorem covector_real (I : Finset (Fin R.f)) (x : 𝔤) :
    D.covector I (complexificationConjugation g₀ x) = conj (D.covector I x) := by
  rw [covector_apply, covector_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h : conj (D.lengthSq i) = D.lengthSq i := by
    have he := D.pairing_real i (D.vector i)
    have hr : complexificationConjugation g₀ (D.vector i) = D.vector i := by
      rw [vector, complexificationConjugation_tmul, map_one]
    rw [hr] at he
    exact he.symm
  rw [map_mul, map_inv₀, h, D.pairing_real]

theorem covector_on_parabolic (hne : ∀ i, D.vector i ≠ 0) (x : p) :
    D.covector I x.val = (ξ₀) (S.projection x) := by
  rw [covector_apply, lineDirection_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [D.parabolic_axis, inv_mul_cancel_left₀ (D.lengthSq_ne_zero i (hne i))]

theorem covector_on_compact (I : Finset (Fin R.f)) (x : P.k) :
    D.covector I x.val = 0 := by
  rw [covector_apply]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [D.compact_axis, mul_zero]

/-- The normalized compact realization has the split covector given
by the orthogonal axes, with exactly the moving indices in its support. -/
theorem normalized_action (hne : ∀ i, D.vector i ≠ 0) (hP : P.AdjointDefinedOverReal)
    (hκ : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (hspan : (p).toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hinter : ∀ x : p, x.val ∈ P.k → x ∈ N.parabolicData.parabolicPair.inclusion.range) :
    ∃ C : CompactAction κ (P.pairCoordinatesConjugation hP) (family),
      C.ζ = D.covector I ∧ ∃ F : C.F ≃ₗ[ℂ] Z.V, ∀ (t : Ray) (x : ((family) o).V),
        F (C.ev x) = N.parameterEvaluation P.preservesBracket
          (splitLine N S (ν₀) (ξ₀) t.val) Z (C.E t x) := by
  refine ordinary_compact_action N Z κ hP hκ hspan hinter (splitLine N S (ν₀) (ξ₀))
    (fun _ ↦ S.compact_trivial _) (D.covector I) (D.covector_real I)
    (D.covector_on_compact I) ?_
  intro t x
  simp only [splitLine, S.differential, D.covector_on_parabolic hne, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, zero_mul, add_zero, add_sub_cancel_left]

end SplitAxes
end IntegralDatum
end ClassicalFPP.SectionSix
