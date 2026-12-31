import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneEvenTest
import AlgebraicFPP.PlaneEvenReflection
import ClassicalFPP.RestrictedPositiveRootMultiplicity
import ClassicalFPP.CompactTypeNegativeRootWeightBasis

/-! The even Weyl group on the oriented compact weights. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 270000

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
def evenOperators (E : Basis (Fin r ⊕ Fin b) ℂ D.h)
    (d : P.k →ₗ⁅ℂ⁆ End ℂ V) (i : Fin r) : End ℂ V :=
   (2:ℂ) • d (E (.inl i))

include L C in
omit [Q.ambientPair.Presentation] [P.pairCoordinates.Presentation] in
theorem stable_even_weights [FiniteDimensional ℂ V] (d : P.k →ₗ⁅ℂ⁆ End ℂ V)
    (w : Fin r → ℤ) (hw : occurs (evenOperators (signedAxes E o) d) w)
    (i j : Fin r) (hij : i < j) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    occurs (evenOperators (signedAxes E o) d) (reflectPair i j s w) := by
  let F := signedAxes E o
  have hr : F.dualBasis (.inl i) - (s:ℂ) • F.dualBasis (.inl j) ∈
      Set.range (fun γ : D.h.root ↦ γ.1.toLinear) := by
    rw [L.roots]
    exact .inl (pair_root E o hij hs)
  obtain ⟨γ,hγ⟩ := hr
  have hc := L.coroots γ
  have hY : D.coroot γ = F (.inl i) - (s:ℂ) • F (.inl j) := by
    obtain ⟨c,hc⟩ := hc
    have hprop := signed_prop E o (Y := D.coroot γ) (γ := γ.1.toLinear) (c := c) hc
    exact pair_coroot F (show (Sum.inl i : Fin r ⊕ Fin b) ≠ .inl j by simp [hij.ne])
      (Y := D.coroot γ) (γ := γ.1.toLinear) hs hγ (D.coroot_normalized γ) ⟨c,hprop⟩
  obtain ⟨U,hU⟩ := C.compactRoot_reflection_representation_intertwiner d γ
  let T := (2:ℂ) • (d.comp D.h.incl).toLinearMap
  refine reflect_occurs F T hw hij hs hγ hY U ?_
  intro H
  change ((2:ℂ) • d (D.h.incl (H - γ.1 H • D.coroot γ))) * (U : End ℂ V) =
    (U : End ℂ V) * ((2:ℂ) • d (D.h.incl H))
  rw [smul_mul_assoc,mul_smul_comm]
  exact congrArg ((2:ℂ) • ·) (hU H)

omit [IsKilling ℂ (ℂ ⊗[ℝ] g)] [P.pairCoordinates.Presentation] in
theorem even_evaluation (d : P.k →ₗ⁅ℂ⁆ End ℂ V)
    (w : Fin r → ℤ) {x : V} (hw : weight (evenOperators E d) (fun i ↦ (w i:ℂ)) x)
    (t : Fin r → ℤ) :
    d (D.h.incl ((2:ℂ) • evenTest E t)) x = (pairing t w : ℂ) • x := by
  have h (i : Fin r) : (2:ℂ) • d (D.h.incl (E (.inl i))) x = (w i:ℂ) • x := hw i
  simp only [evenTest, map_smul,map_sum,LinearMap.smul_apply,LinearMap.sum_apply,
    pairing,Int.cast_sum,Int.cast_mul,Finset.sum_smul,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_comm,h,mul_smul]

omit [IsKilling ℂ (ℂ ⊗[ℝ] g)] [P.pairCoordinates.Presentation] in
theorem even_highest_value {ψ : Dual ℂ D.h} {l : Fin r → ℤ}
    (hψ : ∀ i, 2 * ψ (E (.inl i)) = (l i : ℂ)) (t : Fin r → ℤ) :
    ψ ((2:ℂ) • evenTest E t) = (pairing t l : ℂ) := by
  simp only [evenTest,map_smul,map_sum,smul_eq_mul,Finset.mul_sum,
    pairing,Int.cast_sum,Int.cast_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm,hψ]

include L C in
theorem diagram_even_weights {σ : CompactType A} {ψ : Dual ℂ D.h} {l : Fin r → ℤ}
    (hσ : D.IsHighestWeight σ ψ)
    (hψ : ∀ i, 2 * ψ (signedAxes E o (.inl i)) = (l i : ℂ)) :
    Diagram l (occurs (evenOperators (signedAxes E o) (P.compactRationalAction σ.action))) := by
  refine ⟨stable_even_weights C E L o _,?_⟩
  rintro w ⟨v,hv,hw⟩ t ht
  obtain ⟨x,hx,hc,hp⟩ := (P.compactTypeGKModule_highest_iff C.ambientPoints D σ ψ).mp hσ
  let H := (2:ℂ) • evenTest (signedAxes E o) t
  have hd (γ : D.h.root) (hn : (γ.1 D.positiveElement).re < 0) : (γ.1 H).re ≤ 0 := by
    have h := L.chamber.even_test E o (γ := γ.1.toLinear) (L.roots ▸ Set.mem_range_self γ) hn ht
    change ((γ.1 : Dual ℂ D.h) ((2:ℂ) • evenTest (signedAxes E o) t)).re ≤ 0
    rw [map_smul,two_smul,Complex.add_re]
    exact add_nonpos h h
  obtain ⟨_,_,hb⟩ := C.compactType_weightEvaluation_of_highestWeight
    (P.compactTypeGKModule C.ambientPoints σ) (P.compactTypeGKModule_irreducible C.ambientPoints σ)
    H hd ψ x hx hc hp
  by_contra! h
  have hs : (ψ H).re < (pairing t w : ℂ).re := by
    rw [show ψ H = _ from even_highest_value (signedAxes E o) hψ t,Complex.intCast_re,Complex.intCast_re]
    exact_mod_cast h
  have hm := End.mem_eigenspace_iff.mpr (even_evaluation (signedAxes E o) (P.compactRationalAction σ.action) w hw t)
  exact hv (show v ∈ (⊥ : Submodule ℂ (Fin σ.dim → ℂ)) by rw [← hb _ hs]; exact hm)

#print axioms diagram_even_weights
end ClassicalFPP.SectionSeven
