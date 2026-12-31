import SharedGK.Modules.Basic
import AlgebraicFPP.PlanePrefixNorm
import AlgebraicFPP.PlaneFibre
import ClassicalFPP.CorestrictionTensor

/-! At each simultaneous positive string the lower bounds for the
paired circles give the prefix inequalities of §7, p. 55. -/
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

open RationalComodule TauCeti.Comodule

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


abbrev compactRestriction (j : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B) (σ : CompactType A) :
    TauCeti.Comodule ℂ B (Fin σ.dim → ℂ) :=
  corestrictRationalComodule j.toCoalgHom σ.action

/-- Positive string projections, allowing translation by components
of the compact inducing subgroup. The lift of the full rotation to the
inducing subgroup is denoted by z. -/
structure PositiveStrings (hr : r ≤ b) (E : Basis (Fin r ⊕ Fin b) ℂ D.h)
    (l : Fin r → ℕ) (R : SpinTorus D E)
    (j : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B) (Z : TauCeti.Comodule ℂ B L) (W : Type)
    [AddCommGroup W] [Module ℂ W] where
  pr : (Fin r → ℕ) → L →ₗ[ℂ] W
  separate : ∀ y, y ≠ 0 → ∃ (k : B →ₐ[ℂ] ℂ) (n : Fin r → ℕ), pr n (atPoint k Z y) ≠ 0
  rot : Fin r → Dual ℂ B
  tangent : ∀ i, (rot i).comp j.toCoalgHom.toLinearMap =
    tangentFunctional _ (P.compactTangentEquiv (D.h.incl (pairedPlane hr E i)))
  weight : ∀ i n y, pr n (rowAction Z (rot i) y) =
    (((l i : ℤ) + 2*n i : ℤ) : ℂ) • pr n y
  z : B →ₐ[ℂ] ℂ
  full : z.comp j.toAlgHom = R.z
  spin : ∀ y, atPoint z Z y = -y

namespace PositiveStrings
variable {hr E j R} {l : Fin r → ℕ} (S : PositiveStrings hr E l R j Z W)
    (m : letI := compactRestriction j σ; letI := Z; Hom ℂ B (Fin σ.dim → ℂ) L)

def projection (n : Fin r → ℕ) : (Fin σ.dim → ℂ) →ₗ[ℂ] W :=
  letI := compactRestriction j σ
  letI := Z
  (S.pr n).comp m.toLinearMap

omit [P.pairCoordinates.Presentation] [IsKilling ℂ (ℂ ⊗[ℝ] g)] in
theorem nonzero (hm : letI := compactRestriction j σ; letI := Z; m.toLinearMap ≠ 0) :
    ∃ n, S.projection m n ≠ 0 := by
  let _ := compactRestriction j σ
  let _ := Z
  obtain ⟨x,hx⟩ : ∃ x, m.toLinearMap x ≠ 0 := by
    by_contra! h
    exact hm (LinearMap.ext h)
  obtain ⟨k,n,hk⟩ := S.separate _ hx
  refine ⟨n,fun hn ↦ hk ?_⟩
  rw [atPoint_natural k m.toLinearMap m.map_coact]
  exact LinearMap.congr_fun hn _

omit [P.pairCoordinates.Presentation] [IsKilling ℂ (ℂ ⊗[ℝ] g)] in
theorem rotated (n : Fin r → ℕ) (i : Fin r) (v : Fin σ.dim → ℂ) :
    S.projection m n (P.compactRationalAction σ.action (D.h.incl (pairedPlane hr E i)) v) =
      (((l i : ℤ) + 2*n i : ℤ) : ℂ) • S.projection m n v := by
  let _ := compactRestriction j σ
  let _ := Z
  have he : rowAction (compactRestriction j σ) (S.rot i) v =
      P.compactRationalAction σ.action (D.h.incl (pairedPlane hr E i)) v := by
    refine (corestrict_coactComponent j.toCoalgHom σ.action (S.rot i) v).trans ?_
    rw [S.tangent]
    rfl
  change S.pr n (m (P.compactRationalAction σ.action (D.h.incl (pairedPlane hr E i)) v)) = _
  rw [← he,← rowAction_natural,S.weight]
  rfl

omit [P.pairCoordinates.Presentation] [IsKilling ℂ (ℂ ⊗[ℝ] g)] in
include S in
theorem sign (v : Fin σ.dim → ℂ) :
    letI := compactRestriction j σ
    letI := Z
    m.toLinearMap (atPoint R.z σ.action v) = -m.toLinearMap v := by
  let _ := compactRestriction j σ
  let _ := Z
  have he : atPoint S.z (compactRestriction j σ) v = atPoint R.z σ.action v := by
    rw [← S.full]
    exact corestrict_coactComponent j.toCoalgHom σ.action S.z.toLinearMap v
  rw [← he,← atPoint_natural S.z m.toLinearMap m.map_coact,S.spin]

#print axioms rotated
end PositiveStrings
end ClassicalFPP.SectionSeven
