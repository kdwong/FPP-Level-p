import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagFullTurn
import AlgebraicFPP.IntegralExchange
import ClassicalFPP.SectionSixOrdinaryData

/-! Invariance of a full turn under interchange of the two compact rows. -/

set_option Elab.async false
noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open ClassicalFPP.SectionThree ClassicalFPP.SectionFour TauCeti.Comodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option quotPrecheck false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

open ClassicalFPP.SectionFive

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation] {D : CompactWeightData P}
  {X : HC.{0} ρP.pair} {μ : CompactType A₀} {η : Dual ℂ D.h} {h23 : ABPTV.Theorem23Statement P}


open SectionSeven
variable {ι : Type} [Fintype ι] [DecidableEq ι] {b b' : Basis ι ℂ D.h}


variable {ι' : Type} [Fintype ι'] [DecidableEq ι']

def reindexTorus (T : SpinTorus D b) (σ : ι ≃ ι') : SpinTorus D (b.reindex σ) where
  restrict := (restrictTorus σ.symm).comp T.restrict
  z := T.z
  full_rotation i := by
    apply AlgHom.ext
    intro x
    exact (AlgHom.congr_fun (restrictTorus_halfTurn σ.symm i) (T.restrict x)).trans
      (AlgHom.congr_fun (T.full_rotation (σ.symm i)) x)
  tangent i := by
    rw [coordinateTangentMap_comp,LieHom.comp_apply,restrictTorus_tangent,T.tangent,
      Basis.reindex_apply]

theorem IntegralDatum.IntegralPlanes.reindex {e : Basis ι ℂ (Dual ℂ D.h)}
    (H : IntegralDatum.IntegralPlanes D e) (σ : ι ≃ ι') :
    IntegralDatum.IntegralPlanes D (e.reindex σ) := by
  intro c T i h h₁
  refine H _ (reindexTorus T σ.symm) (σ.symm i) ?_ ?_
  · intro j hj
    have hh := h (σ j) (by simpa [Equiv.eq_symm_apply] using hj)
    simpa only [Basis.reindex_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
      Equiv.symm_apply_apply] using hh
  simpa only [Basis.reindex_apply, Equiv.symm_symm, Equiv.apply_symm_apply] using h₁

theorem IntegralDatum.IntegralPlanes.swap {a r : ℕ}
    {e : Basis (Fin a ⊕ Fin r) ℂ (Dual ℂ D.h)}
    (H : IntegralDatum.IntegralPlanes D e) :
    IntegralDatum.IntegralPlanes D (swapRows e) := H.reindex _

#print axioms IntegralDatum.IntegralPlanes.swap
end ClassicalFPP.SectionSix
