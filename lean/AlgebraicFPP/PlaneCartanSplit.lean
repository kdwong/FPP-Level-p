import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneEvenDiagram
import AlgebraicFPP.PlaneIntegralRow
import AlgebraicFPP.PlaneHighestRows
import AlgebraicFPP.PlaneCompactEigenline
import ClassicalFPP.CompactTypeNegativeRootWeightBasis

/-! The two commuting orthogonal factors of a compact type. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 620000

namespace ClassicalFPP.SectionSeven
open SectionSix RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {r b : ℕ} {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} [P.pairCoordinates.Presentation] {D : CompactWeightData P}
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  (C : BottomLayerCartan D Q) (E : Basis (Fin r ⊕ Fin b) ℂ D.h)
  (L : PlaneCoordinates D E)


  (o : PlaneSigns r b 0 1)
open TwoRows
variable {V : Type} [AddCommGroup V] [Module ℂ V]

def oddOperators (E : Basis (Fin r ⊕ Fin b) ℂ D.h)
    (d : P.k →ₗ⁅ℂ⁆ End ℂ V) (i : Fin b) : End ℂ V :=
   d (E (.inr i))

omit [IsKilling ℂ (ℂ ⊗[ℝ] g)] [P.pairCoordinates.Presentation] in
theorem split_eigenvector (d : P.k →ₗ⁅ℂ⁆ End ℂ V) {v : V}
    {ψ : Dual ℂ D.h} {l : Fin r → ℕ} {β : Fin b → ℂ}
    (ha : ∀ i, 2 * ψ (E (.inl i)) = topValue l i)
    (hb : ∀ i, ψ (E (.inr i)) = β i) :
    (∀ H : D.h, d (H : P.k) v = ψ H • v) ↔
    weight (evenOperators E d) (topValue l) v ∧ weight (oddOperators E d) β v := by
  constructor
  · intro h
    constructor
    · intro i
      rw [evenOperators,LinearMap.smul_apply,h,smul_smul,ha]
    intro i
    rw [oddOperators,h,hb]
  rintro ⟨ht,hs⟩
  let f := (LinearMap.applyₗ (R := ℂ) v).comp (d.comp D.h.incl).toLinearMap
  have eq : f = ψ.smulRight v := by
    apply E.ext
    rintro (i|j)
    · change d (E (.inl i)) v = ψ _ • v
      apply smul_right_injective V (by norm_num : (2:ℂ) ≠ 0)
      dsimp only
      rw [smul_smul (2:ℂ) (ψ _) v,ha]
      exact ht i
    change d (E (.inr j)) v = ψ _ • v
    rw [hb]
    exact hs j
  exact fun H ↦ DFunLike.congr_fun eq H

variable {σ : CompactType A} {ψ : Dual ℂ D.h}
include C L in
theorem highest_rows {l : Fin r → ℕ} {β : Fin b → ℂ}
    (hσ : D.IsHighestWeight σ ψ)
    (ha : ∀ i, 2 * ψ (signedAxes E o (.inl i)) = topValue l i)
    (hb : ∀ i, ψ (signedAxes E o (.inr i)) = β i)
    {R S : Subalgebra ℂ (End ℂ (Fin σ.dim → ℂ))} (hrs : TwoRows R S)
    (h₁ : ∀ i, evenOperators (signedAxes E o) (P.compactRationalAction σ.action) i ∈ R)
    (h₂ : ∀ i, oddOperators (signedAxes E o) (P.compactRationalAction σ.action) i ∈ S) :
    ∃ u, HighestRows R S u (evenOperators (signedAxes E o) (P.compactRationalAction σ.action))
      (oddOperators (signedAxes E o) (P.compactRationalAction σ.action)) l β := by
  obtain ⟨v,hv,hc,hp⟩ := (P.compactTypeGKModule_highest_iff C.ambientPoints D σ ψ).mp hσ
  let d := P.compactRationalAction σ.action
  have h := (split_eigenvector (signedAxes E o) d (v := v) ha hb).mp hc
  refine ⟨v,hrs,h₁,h₂,hv,h.1,h.2,?_,?_,diagram_even_weights C E L o hσ ha⟩
  · intro z hz hw
    have he := (split_eigenvector (signedAxes E o) d (v := z) ha hb).mpr ⟨hz,hw⟩
    rw [←C.compact_highest_eigenline σ ψ v hv hc hp]
    exact End.mem_eigenspace_iff.mpr (he _)
  obtain ⟨I,e,w,hw⟩ := C.exists_compactType_negativeRootWeightBasis
    (P.compactTypeGKModule C.ambientPoints σ) (P.compactTypeGKModule_irreducible C.ambientPoints σ)
    ψ v hv hc hp
  let e' : Basis I ℂ (Fin σ.dim → ℂ) := e
  let _ : Finite I := Module.Finite.finite_basis e'
  refine ⟨I,Fintype.ofFinite I,e',fun j ↦ ?_⟩
  let m := ψ + ((w j).map fun α ↦ α.val.1.toLinear).sum
  have h' (H : D.h) : d H (e' j) = m H • e' j := hw j H
  refine ⟨?_,fun i ↦ m (signedAxes E o (.inr i)),fun i ↦ h' _⟩
  obtain ⟨z,hz⟩ := integral_descendant E o (ψ := ψ) (l := highestRow l ∅) ha
    (fun α : {γ : D.h.root // (γ.1 D.positiveElement).re < 0} ↦ α.val.1.toLinear)
    (fun γ ↦ L.roots ▸ Set.mem_range_self γ.val) (w j)
  refine ⟨z,fun i ↦ ?_⟩
  change (2:ℂ) • d (signedAxes E o (.inl i)) (e' j) = (z i:ℂ) • e' j
  rw [h',smul_smul]
  exact congrArg (· • e' j) (hz i)

#print axioms highest_rows
end ClassicalFPP.SectionSeven
