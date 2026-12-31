import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneFrameColumns
import AlgebraicFPP.PlaneCircleConjugation
import AlgebraicFPP.PlaneExchangePlacement

/-! The two-plane general linear algebra in a coarser orthogonal Levi. -/
noncomputable section
open Module Matrix LieAlgebra
open scoped Classical Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


namespace ClassicalFPP.SectionSeven.PlaneExchange
attribute [local instance 100] LieRing.ofAssociativeRing
open Axes

open OrdinaryGrading
variable {J g : Type} [Fintype J] [DecidableEq J] [LieRing g] [LieAlgebra ℂ g]
    {Q : Matrix J J ℂ} (L : g →ₗ⁅ℂ⁆ Matrix J J ℂ) (F : HyperbolicFrame Q (Fin 4))

structure Inside : Prop where
  faithful : Function.Injective L
  skew : ∀ Y, L Y ∈ skewAdjointMatricesLieSubalgebra Q
  scalar : ∀ Y, ⁅F.gl 1,L Y⁆ = 0
  range : ∀ X, ∃ Y, L Y = F.gl X

namespace Inside
variable {L F} (V : Inside L F)

noncomputable def lift : Mat →ₗ⁅ℂ⁆ g where
  toFun X := (V.range X).choose
  map_add' X Y := V.faithful (by
    rw [map_add L,(V.range _).choose_spec,(V.range _).choose_spec,(V.range _).choose_spec,map_add])
  map_smul' c X := V.faithful (by
    rw [map_smul L,(V.range _).choose_spec,(V.range _).choose_spec,map_smul];rfl)
  map_lie' {X Y} := V.faithful (by
    rw [L.map_lie,(V.range _).choose_spec,(V.range _).choose_spec,(V.range _).choose_spec,
      F.gl.map_lie])

theorem realize (X : Mat) : L (V.lift X) = F.gl X := (V.range X).choose_spec

theorem inj : Function.Injective V.lift := by
  intro X Y h
  apply F.inj
  rw [← V.realize,← V.realize,h]

theorem spans {H : g} {s : ℂ} (h : L H = s • F.gl M) (C : Matˣ) (Y : g) :
    ⁅H,Y⁆ ∈ LinearMap.range (V.lift.comp (change C)).toLinearMap := by
  obtain ⟨x,hx⟩ := surj_change C (s • ⁅M,F.restrict (L Y)⁆)
  refine ⟨x,V.faithful ?_⟩
  change L (V.lift (change C x)) = _
  rw [V.realize,hx,map_smul,L.map_lie,h,smul_lie,F.support _ (V.skew Y) (V.scalar Y)]

theorem disjoint {Z : g} (hz : F.gl 1 * L Z = 0) (hz' : L Z * F.gl 1 = 0)
    (X : Mat) : ⁅Z,V.lift X⁆ = 0 := by
  apply V.faithful
  rw [L.map_lie,V.realize,map_zero,← lie_skew,F.orthogonal_to (V.skew Z) hz hz',neg_zero]

end Inside

variable {G : Matrix J J ℂ} (hG : G ∈ skewAdjointMatricesLieSubalgebra Q)
    (inj : Function.Injective L)
    (hc : ∀ Y, (∃ U, L U = Y) ↔ Y ∈ skewAdjointMatricesLieSubalgebra Q ∧ ⁅G,Y⁆ = 0)

include hG inj hc in
theorem inside {t : ℂ} (h : ∀ Y : Matrix J J ℂ, ⁅G,Y⁆ = 0 → ⁅F.gl 1,Y⁆ = 0)
    (h₁ : F.gl 1 * (G - t • F.gl 1) = 0) (h₂ : (G - t • F.gl 1) * F.gl 1 = 0) :
    Inside L F := by
  refine ⟨inj,fun y ↦ ((hc _).mp ⟨y,rfl⟩).1,
    fun y ↦ h _ ((hc _).mp ⟨y,rfl⟩).2,fun x ↦ (hc _).mpr ⟨F.member x,?_⟩⟩
  have hz : G - t • F.gl 1 ∈ skewAdjointMatricesLieSubalgebra Q :=
    (skewAdjointMatricesLieSubalgebra Q).sub_mem hG
      ((skewAdjointMatricesLieSubalgebra Q).smul_mem t (F.member 1))
  have e := F.orthogonal_to hz h₁ h₂ x
  have h₀ : ⁅x,(1:Mat)⁆ = 0 := by rw [Ring.lie_def,Matrix.mul_one,Matrix.one_mul,sub_self]
  rw [lie_sub,lie_smul,← F.gl.map_lie,h₀,map_zero,smul_zero,sub_zero] at e
  rw [← lie_skew,e,neg_zero]

#print axioms Inside.spans
#print axioms inside
end ClassicalFPP.SectionSeven.PlaneExchange
