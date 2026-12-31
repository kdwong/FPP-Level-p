import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneOddAxis
import AlgebraicFPP.PlaneOddSquare
import AlgebraicFPP.PlaneOddRoots

/-! A highest weight with first odd coordinate one half gives a spin action. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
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


variable [NeZero b] {σ : CompactType A} {ψ : Dual ℂ D.h}

include L in
omit [Q.ambientPair.Presentation] [P.pairCoordinates.Presentation] [IsKilling ℂ (ℂ ⊗[ℝ] g)] in
theorem half_odd_descends (hψ : ψ (E (.inr 0)) = 1/2)
    (s : List {γ : D.h.root // (γ.1 D.positiveElement).re < 0}) :
    ∃ n : ℕ, (ψ + (s.map fun γ ↦ γ.val.1.toLinear).sum) (E (.inr 0)) = (1:ℂ)/2 - n := by
  induction s with
  | nil => exact ⟨0,by simp [hψ]⟩
  | cons α s ih =>
    obtain ⟨m,hm⟩ := ih
    obtain ⟨n,hn⟩ := L.chamber.first_odd E (γ := α.val.1.toLinear) (L.roots ▸ Set.mem_range_self α.val) α.property
    refine ⟨m+n,?_⟩
    rw [List.map_cons,List.sum_cons,←add_assoc,add_right_comm,LinearMap.add_apply,hm,hn,Nat.cast_add]
    ring

include L C in
theorem odd_rotation_square (hσ : D.IsHighestWeight σ ψ)
    (hψ : ψ (E (.inr 0)) = 1/2) :
    let T := (2 * Complex.I : ℂ) • P.compactRationalAction σ.action (E (.inr 0))
    T * T = -1 := by
  obtain ⟨v,hv,hc,hp⟩ := (P.compactTypeGKModule_highest_iff C.ambientPoints D σ ψ).mp hσ
  obtain ⟨I,e,w,hw⟩ := C.exists_compactType_negativeRootWeightBasis
    (P.compactTypeGKModule C.ambientPoints σ) (P.compactTypeGKModule_irreducible C.ambientPoints σ)
    ψ v hv hc hp
  obtain ⟨U,hU⟩ := L.short_inversion C E (P.compactRationalAction σ.action) 0
  refine spin_square_of_descending e _ ?_ U hU
  intro i
  obtain ⟨n,hn⟩ := half_odd_descends E L hψ (w i)
  exact ⟨n,by rw [← hn]; exact hw i _⟩

#print axioms odd_rotation_square
end ClassicalFPP.SectionSeven
