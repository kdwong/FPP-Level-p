import SharedGK.Modules.Basic
import AlgebraicFPP.PlanePositiveStrings
import AlgebraicFPP.CompactKernelScalars

/-! Lowestness on the full compact picture of the mixed induction. -/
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

open RationalComodule TauCeti.Comodule WithConv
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


namespace PositiveStrings

variable {hr E j R} {l : Fin r → ℕ} (S : PositiveStrings hr E l R j Z W)
    (m : letI := compactRestriction j σ; letI := Z; Hom ℂ B (Fin σ.dim → ℂ) L)
    (hm : letI := compactRestriction j σ; letI := Z; m.toLinearMap ≠ 0)

include C S hm in
omit [P.pairCoordinates.Presentation] [Q.ambientPair.Presentation] in
theorem genuine (hz : ∀ Y, atPoint R.z P.adjoint Y = Y) :
    ∀ v, atPoint R.z σ.action v = -v := by
  let _ := compactRestriction j σ
  let _ := Z
  let _ : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) :=
    Module.Finite.of_injective P.inclusion.toLinearMap P.injective_inclusion
  let k := toConv R.z
  have he (t) : conjugateTangent k t = t := by
    apply P.injective_inclusion
    exact (P.pairCoordinates.inclusion_conjugateTangent P.preservesBracket P.adjoint_differential
      (LieAlgebra.center_eq_bot (R := ℂ) (L := ℂ ⊗[ℝ] g)) k t).symm.trans (hz (P.inclusion t))
  obtain ⟨s,hs⟩ := scalar_of_conjugate_eq C.ambientPoints C.ambientConnected k he σ.action σ.simple
  change ∀ v, atPoint R.z σ.action v = s • v at hs
  obtain ⟨x,hx⟩ : ∃ x, m.toLinearMap x ≠ 0 := by
    by_contra! h
    exact hm (LinearMap.ext h)
  have h := S.sign m x
  rw [hs,map_smul] at h
  have es := smul_left_injective ℂ hx (h.trans (neg_one_smul ℂ (m x)).symm)
  intro v
  rw [hs,es,neg_one_smul]

include C S in
theorem lowest (G : PlaneCoordinates D E) (hz : ∀ Y, atPoint R.z P.adjoint Y = Y)
    (ho : μ.Occurs c) (hμ : D.IsHighestWeight μ χ) (base : PlaneRows E.dualBasis a 0 χ)
    (he : ∀ i, l i = a i + 1) (hb : ∀ i, l i ≤ 2 * (b-r) + 3)
    (hf : ∀ δ : CompactType A, δ.Occurs c →
      letI := compactRestriction j δ
      letI := Z
      ∃ f : Hom ℂ B (Fin δ.dim → ℂ) L, f.toLinearMap ≠ 0) :
    D.IsLowest c μ := by
  refine ⟨ho,χ,hμ,fun δ ψ hocc hψ ↦ ?_⟩
  let _ := compactRestriction j δ
  let _ := Z
  obtain ⟨f,hf⟩ := hf δ hocc
  obtain ⟨p,q,hpq⟩ := plane_rows_of_type C E R G (S.genuine C f hf hz) hψ
  obtain ⟨s,hs,hs'⟩ := G.norm
  obtain ⟨n,hn⟩ := S.nonzero f hf
  refine PlaneRows.minimum E.dualBasis hr base hpq G.shift hs hs' (fun i ↦ ?_) ?_
  · have := he i
    have := hb i
    omega
  apply plane_prefix_inequality C hr E G hψ hpq _ hn (fun i ↦ (l i : ℤ) + 2*n i)
    (fun i ↦ by have := he i; omega) (S.rotated f n)

#print axioms lowest
end PositiveStrings
end ClassicalFPP.SectionSeven
