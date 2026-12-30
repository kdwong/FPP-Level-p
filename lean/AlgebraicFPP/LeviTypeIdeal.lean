import AlgebraicFPP.CompactIdealGrading

/-! A compact Levi type is trivial on an ideal if the highest weight
vanishes on its Cartan part. -/

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct

set_option maxHeartbeats 990000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)


local notation "L" => Q.l.comap P.k.incl
/-- A compact Levi type of highest weight ζ has zero differential on
any ideal on which its highest weight vanishes. -/
theorem leviType_ideal_trivial (τ : LeviCompactType B) (ζ : C.Weight)
    (hζ : C.IsLeviHighestWeight τ ζ) (A : LieIdeal ℂ (L))
    (hA : ∀ Y : D.h, C.compactCartanIntoLevi Y ∈ A → ζ Y = 0) :
    letI := τ.action
    ∀ x : AlgebraicGroupLieAlgebra ℂ B, C.compactLeviLieEquiv x ∈ A →
      ∀ w, RationalComodule.lieAction (B := B) (Fin τ.dim → ℂ) x w = 0 := by
  let V := Fin τ.dim → ℂ
  letI := τ.action
  let J := AlgebraicGroupLieAlgebra ℂ B
  let e := C.compactLeviLieEquiv
  letI : FiniteDimensional ℂ J := Module.Finite.of_injective e.toLinearEquiv.toLinearMap e.injective
  letI : Nontrivial V := τ.simple.1
  let dJ := RationalComodule.lieAction (B := B) V
  letI : LieRingModule J V := LieRingModule.compLieHom V dJ
  letI : LieModule ℂ J V := LieModule.compLieHom V dJ
  letI : LieModule.IsIrreducible ℂ J V :=
    RationalComodule.lieIrreducible_of_simple_of_connected C.leviPoints C.leviConnected τ.simple
  let d := dJ.comp e.symm.toLieHom
  letI : LieRingModule (L) V := LieRingModule.compLieHom V d
  letI : LieModule ℂ (L) V := LieModule.compLieHom V d
  letI : LieModule.IsIrreducible ℂ (L) V := lieIrreducible_pullback_equiv e.symm
  obtain ⟨v,hv,hcart,hpos⟩ := hζ
  have hd (T : D.h) : e.symm (C.compactCartanIntoLevi T) = C.tangent T :=
    e.injective ((e.apply_symm_apply _).trans (C.compactLeviLieEquiv_tangent T).symm)
  have hc (T : D.h) : ⁅C.compactCartanIntoLevi T,v⁆ = ζ T • v := by
    change dJ (e.symm (C.compactCartanIntoLevi T)) v = _
    rw [hd]
    exact hcart T
  have hp (X : L) (hx : (X : P.k) ∈ positiveRootSubalgebra D.h D.positiveElement) :
      ⁅X,v⁆ = 0 := by
    apply hpos (e.symm X)
    refine ⟨X,hx,?_⟩
    rw [← C.compactLeviLieEquiv_ambient,e.apply_symm_apply]
    rfl
  have hall := C.compact_ideal_kills (L).incl Subtype.val_injective
    C.compactCartanIntoLevi (fun _ ↦ rfl) ζ v hv hc hp A hA
  intro x hx w
  have hx' := hall (e x) hx w
  change dJ (e.symm (e x)) w = 0 at hx'
  rw [e.symm_apply_apply] at hx'
  exact hx'

end ClassicalFPP.BottomLayerCartan
