import SharedGK.Modules.Basic
import AlgebraicFPP.OrientedReflection
import ClassicalFPP.SectionSixSplitAxes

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
  {P : CartanPair A g₀} [P.pairCoordinates.Presentation] {M : GKCoordinates B l} [ρ : M.Presentation]
  (N : NormalizedData P.pairCoordinates M) (Z : Representations.{0} M)
  (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "p" => N.parabolicData.parabolic
local notation "θ" => complexificationLieEquiv P.theta
local notation "r₀" => N.parabolicData.compact.coordinate
local notation "proj₀" => N.parabolicData.projection
variable {a : Type} [AddCommGroup a] [Module ℂ a] (S : SplitData N a)

namespace IntegralDatum

variable {R : IntegralDatum} {I : Finset (Fin R.f)} (E : R.SplitCoordinates a)
  (c : R.CartanSigns I)


namespace CartanSigns

/-- The diagonal action on scalar blocks. A two-dimensional block
is fixed pointwise by the correcting reflection. -/
def scalarSign : Fin R.f ⊕ Fin R.r → ℂ :=
  Sum.elim (fun i ↦ (c.reflection (.inl (R.realAxis i)) : ℂ)) (fun _ ↦ 1)

theorem scalarSign_sq (i : Fin R.f ⊕ Fin R.r) : c.scalarSign i * c.scalarSign i = 1 := by
  cases i with
  | inr i => exact one_mul _
  | inl i =>
    rcases Nat.mod_two_eq_zero_or_one (R.c + R.d) with h|h
    · simp [scalarSign, c.inner (.inl h)]
    rcases Nat.mod_two_eq_zero_or_one R.c with h'|h'
    · simp [scalarSign, c.inner (.inr h')]
    obtain ⟨j,hj⟩ := c.outer ⟨h,h'⟩
    simp only [scalarSign, Sum.elim_inl, hj]
    split <;> norm_num

def correct : a →ₗ[ℂ] a :=
  E.symm.toLinearMap.comp
    ((LinearMap.pi fun i ↦ c.scalarSign i • (LinearMap.proj i)).comp E.toLinearMap)

theorem correct_apply (x : a) (i : Fin R.f ⊕ Fin R.r) :
    E (correct E c x) i = c.scalarSign i * E x i := by
  simp only [correct, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, LinearMap.pi_apply, LinearMap.smul_apply,
    LinearMap.proj_apply,smul_eq_mul]

theorem correct_correct (x : a) : correct E c (correct E c x) = x := by
  apply E.injective
  ext i
  rw [correct_apply,correct_apply,← mul_assoc,c.scalarSign_sq,one_mul]

end CartanSigns

namespace SplitAxes
variable {N S E} (D : SplitAxes N S E)

/-- On a real split subspace the restriction of the Killing form is
nondegenerate, by positivity of the Cartan form. -/
theorem split_ext
    (hi : Function.Injective D.incl)
    (hp : ∀ y, D.incl y ∈ P.p)
    (hr : ∀ y, complexificationConjugation g₀ (D.incl y) ∈ LinearMap.range D.incl)
    {u v : a}
    (h : ∀ y, killingForm ℂ (𝔤) (D.incl u) (D.incl y) =
      killingForm ℂ (𝔤) (D.incl v) (D.incl y)) : u = v := by
  apply sub_eq_zero.mp
  apply hi
  rw [map_zero]
  by_contra hn
  obtain ⟨y,hy⟩ := hr (u-v)
  have hz : killingForm ℂ (𝔤) (D.incl (u-v)) (D.incl y) = 0 := by
    rw [map_sub, map_sub, LinearMap.sub_apply, h y, sub_self]
  have hb := P.cartanHermitianForm_positive _ hn
  rw [P.cartanHermitianForm_eq, ← hy, P.complexificationTheta_neg (hp _),
    map_neg, neg_neg, LieModule.traceForm_comm ℂ (𝔤) (𝔤), hz, Complex.zero_re] at hb
  exact (lt_irrefl _ hb)

theorem correct_projection
    (hi : Function.Injective D.incl)
    (hp : ∀ y, D.incl y ∈ P.p)
    (hr : ∀ y, complexificationConjugation g₀ (D.incl y) ∈ LinearMap.range D.incl)
    (φ : (𝔤) ≃ₗ⁅ℂ⁆ (𝔤))
    (hφ : ∀ i, φ (D.incl (E.symm (Pi.single i 1))) =
      c.scalarSign i • D.incl (E.symm (Pi.single i 1)))
    (x z : N.parabolicData.parabolic) (he : φ x.val = z.val) :
    S.projection z = c.correct E (S.projection x) := by
  have heq : φ.toLieHom.toLinearMap.comp D.incl =
      D.incl.comp (c.correct E) := by
    apply ((Pi.basisFun ℂ _).map E.symm).ext
    intro i
    have hs : c.correct E (E.symm (Pi.single i 1)) =
        c.scalarSign i • E.symm (Pi.single i 1) := by
      apply E.injective
      ext j
      rw [CartanSigns.correct_apply, E.apply_symm_apply, map_smul, E.apply_symm_apply,
        Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split
      · subst j
        rfl
      simp
    simp only [Module.Basis.map_apply, Pi.basisFun_apply,LinearMap.comp_apply]
    rw [hs,map_smul]
    exact hφ i
  have ha (y : a) : φ (D.incl y) = D.incl (c.correct E y) := LinearMap.congr_fun heq y
  apply D.split_ext hi hp hr
  intro y
  conv_lhs => rw [← D.projection z, ← he, ← CartanSigns.correct_correct E c y,
    ← ha, killingForm_of_equiv_apply]
  conv_rhs => rw [← ha, ← CartanSigns.correct_correct E c y, ← ha, killingForm_of_equiv_apply]
  exact D.projection x _

end SplitAxes
end IntegralDatum
end ClassicalFPP.SectionSix
