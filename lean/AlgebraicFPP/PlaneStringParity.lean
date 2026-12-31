import SharedGK.Modules.Basic
import AlgebraicFPP.PlanePositiveStrings

/-! Recovering the positive strings from the even orientation sum on
the small inducing Levi. The identity projection alone would not
separate the distinct orientations. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

namespace ClassicalFPP.SectionSeven
open SectionSix
open SectionFive (prefixSum)

open RationalComodule TauCeti.Comodule Representation SpinClifford
variable {r b : ℕ} {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} [P.pairCoordinates.Presentation] {D : CompactWeightData P}
  {B₀ : Type} [CommRing B₀] [HopfAlgebra ℂ B₀]
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {Q : ProperThetaStableParabolic P B₀} [Q.ambientPair.Presentation]
  (C : BottomLayerCartan D Q) (hr : r ≤ b) (E : Basis (Fin r ⊕ Fin b) ℂ D.h)
  {μ σ : CompactType A} {χ ψ : Dual ℂ D.h} {a p : Fin r → ℕ} {q : Fin b → ℕ}

variable {L W V : Type} [AddCommGroup L] [Module ℂ L] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup V] [Module ℂ V] {Z : TauCeti.Comodule ℂ B L}
  {c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) V} (R : SpinTorus D E)
  (j : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B)

variable {l : Fin r → ℕ} {I G : Type} [Fintype I] [Group G]
  {M X : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup X] [Module ℂ X]
  {F : CliffordAlgebra (form I) →ₐ[ℂ] End ℂ X}
  {e : PairedAxes r I} {θ : ℂ} {δ : Representation ℂ G W}
  {u : V} {f : V →ₗ[ℂ] X →ₗ[ℂ] M} {H : Fin r → End ℂ V}
  {d : TauCeti.Comodule ℂ B M}
  (U : PlaneFibre l u F e θ δ f H d Z)

/-- A component of positive product of determinants reverses an even set
of oriented circles. Its action on each tensor of discrete-series
weight spaces in the residual spin coordinates is invertible. -/
structure EvenStrings : Prop where
  parity : ∀ a, (∏ i, a i) ≠ 1 → ∀ n, U.pr a n = 0
  reverse : ∀ a, (∏ i, a i) = 1 → ∀ n, ∃ (k : B →ₐ[ℂ] ℂ) (g : W ≃ₗ[ℂ] W),
    ∀ y, U.pr a n y = g (U.pr 1 n (atPoint k Z y))

def PlaneFibre.positive
    (hh : EvenStrings U)
    (ht : ∀ i, (U.rotation i).comp j.toCoalgHom.toLinearMap =
      (2 : ℂ) • tangentFunctional _ (P.compactTangentEquiv (D.h.incl (pairedPlane hr E i))))
    (z : B →ₐ[ℂ] ℂ) (hz : z.comp j.toAlgHom = R.z) (hg : ∀ y, atPoint z Z y = -y) :
    PositiveStrings hr E l R j Z W := by
  refine ⟨U.pr 1,?_,(fun i ↦ (2 : ℂ)⁻¹ • U.rotation i),?_,?_,z,hz,hg⟩
  · intro y hy
    by_contra! h
    apply hy
    apply U.separate
    intro a n
    by_cases ha : (∏ i, a i) = 1
    · obtain ⟨k,g,he⟩ := hh.reverse a ha n
      rw [he,h k n,map_zero]
    rw [hh.parity a ha n,LinearMap.zero_apply]
  · intro i
    rw [LinearMap.smul_comp,ht,inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]
  intro i n y
  have he : rowAction Z ((2 : ℂ)⁻¹ • U.rotation i) y =
      (2 : ℂ)⁻¹ • rowAction Z (U.rotation i) y := by
    let _ := Z
    simp only [rowAction, coactComponent_apply, map_smul, LinearMap.smul_apply]
  rw [he,map_smul,U.weight,smul_smul]
  simp [stringWeight, ← mul_assoc]

#print axioms PlaneFibre.positive
end ClassicalFPP.SectionSeven
