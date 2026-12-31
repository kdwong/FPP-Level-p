import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneStringParity
import AlgebraicFPP.PlanePositiveSeparation

/-! The positive strings from separation under the compact group. -/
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

def PlaneFibre.of_separation
    (hsep : ∀ y, y ≠ 0 → ∃ (k : B →ₐ[ℂ] ℂ) (n : Fin r → ℕ), U.pr 1 n (atPoint k Z y) ≠ 0)
    (ht : ∀ i, (U.rotation i).comp j.toCoalgHom.toLinearMap =
      (2 : ℂ) • tangentFunctional _ (P.compactTangentEquiv (D.h.incl (pairedPlane hr E i))))
    (z : B →ₐ[ℂ] ℂ) (hz : z.comp j.toAlgHom = R.z) (hg : ∀ y, atPoint z Z y = -y) :
    PositiveStrings hr E l R j Z W := by
  refine ⟨U.pr 1,hsep,(fun i ↦ (2 : ℂ)⁻¹ • U.rotation i),?_,?_,z,hz,hg⟩
  · intro i
    rw [LinearMap.smul_comp,ht,inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]
  intro i n y
  have he : rowAction Z ((2 : ℂ)⁻¹ • U.rotation i) y =
      (2 : ℂ)⁻¹ • rowAction Z (U.rotation i) y := by
    let _ := Z
    simp only [rowAction, coactComponent_apply, map_smul, LinearMap.smul_apply]
  rw [he,map_smul,U.weight,smul_smul]
  simp [stringWeight, ← mul_assoc]

#print axioms PlaneFibre.of_separation
end ClassicalFPP.SectionSeven
