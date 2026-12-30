import ClassicalFPP.SectionSixAxisParameters
import ClassicalFPP.SectionSixSplitAction
import ClassicalFPP.CartanHermitianForm

/-! Orthogonal projection and the moving covector. -/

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

/-- Real split axes in the noncompact summand. On the split Cartan
each line is orthogonal to the remaining scalar blocks. The projection
of the ordinary parabolic is the Killing-orthogonal projection. -/
structure SplitAxes (N : NormalizedData P.pairCoordinates M)
    (S : SplitData N a) (E : R.SplitCoordinates a) where
  incl : a →ₗ[ℂ] (ℂ ⊗[ℝ] g₀)
  axis : Fin R.f → g₀
  noncompact : ∀ i, (1 : ℂ) ⊗ₜ[ℝ] axis i ∈ P.p
  split : ∀ i, incl (E.symm (Pi.single (.inl i) 1)) = (1 : ℂ) ⊗ₜ[ℝ] axis i
  orthogonal : ∀ i j, Sum.inl i ≠ j →
    P.cartanHermitianForm ((1 : ℂ) ⊗ₜ[ℝ] axis i) (incl (E.symm (Pi.single j 1))) = 0
  projection : ∀ (x : N.parabolicData.parabolic) (y : a),
    killingForm ℂ (ℂ ⊗[ℝ] g₀) x.val (incl y) =
    killingForm ℂ (ℂ ⊗[ℝ] g₀) (incl (S.projection x)) (incl y)

namespace SplitAxes

variable {N S E} (D : SplitAxes N S E)

def vector (i : Fin R.f) : 𝔤 := (1 : ℂ) ⊗ₜ[ℝ] D.axis i

def lengthSq (i : Fin R.f) : ℂ := (B₀) (D.vector i) (D.vector i)

theorem lengthSq_ne_zero (i : Fin R.f) (hi : D.vector i ≠ 0) : D.lengthSq i ≠ 0 := by
  have hp : 0 < (D.lengthSq i).re := P.cartanHermitianForm_positive _ hi
  exact fun h ↦ lt_irrefl (0 : ℝ) (by simpa only [h, Complex.zero_re] using hp)

omit [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] in
/-- The dual coordinate on a line is the Cartan pairing divided
by the squared length of the corresponding real generator. -/
theorem dual_axis (i : Fin R.f) (x : a) :
    (B₀) (D.vector i) (D.incl x) = D.lengthSq i * E x (.inl i) := by
  let F := ((B₀) (D.vector i)).comp (D.incl.comp E.symm.toLinearMap)
  have h : F = D.lengthSq i • (LinearMap.proj (.inl i)) := by
    apply (Pi.basisFun ℂ _).ext
    intro j
    change (B₀) (D.vector i) (D.incl (E.symm (Pi.basisFun ℂ _ j))) =
      D.lengthSq i * (Pi.basisFun ℂ _ j) (.inl i)
    by_cases hj : Sum.inl i = j
    · subst j
      rw [Pi.basisFun_apply, D.split, Pi.single_eq_same, mul_one]
      rfl
    rw [Pi.basisFun_apply, Pi.single_eq_of_ne hj, mul_zero]
    exact D.orthogonal i j hj
  have he := LinearMap.congr_fun h (E x)
  change (B₀) (D.vector i) (D.incl (E.symm (E x))) = _ at he
  rw [E.symm_apply_apply] at he
  exact he

theorem pairing (i : Fin R.f) (x : 𝔤) :
    (B₀) (D.vector i) x = killingForm ℂ 𝔤 x (D.vector i) := by
  have hr : complexificationConjugation g₀ (D.vector i) = D.vector i := by
    rw [vector, complexificationConjugation_tmul, map_one]
  rw [P.cartanHermitianForm_eq, hr]
  have h := killingForm_of_equiv_apply (θ) x (D.vector i)
  rw [P.complexificationTheta_neg (show D.vector i ∈ P.p from D.noncompact i), map_neg] at h
  exact (congrArg Neg.neg (LieModule.traceForm_comm ℂ 𝔤 𝔤 (D.vector i) ((θ) x))).trans h

theorem parabolic_axis (i : Fin R.f) (x : p) :
    (B₀) (D.vector i) x.val = D.lengthSq i * E (S.projection x) (.inl i) := by
  have h := D.projection x (E.symm (Pi.single (.inl i) 1))
  rw [D.split] at h
  rw [← D.dual_axis, D.pairing, D.pairing]
  exact h

theorem compact_axis (i : Fin R.f) (x : P.k) : (B₀) (D.vector i) x.val = 0 := by
  rw [D.pairing]
  exact P.compact_noncompact_killingForm x ⟨_, D.noncompact i⟩

end SplitAxes
end IntegralDatum
end ClassicalFPP.SectionSix
