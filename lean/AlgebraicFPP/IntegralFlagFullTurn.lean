import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagTorusExt
import ClassicalFPP.SectionSixOrdinaryData

/-! The full turn depends on the unoriented compact plane alone. -/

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

theorem same_full_turn (R : SpinTorus D b) (T : SpinTorus D b') (i : ι)
    (he : b i = b' i) : R.z = T.z := by
  let j : Unit → ι := fun _ ↦ i
  have hh : (restrictTorus j).comp R.restrict = (restrictTorus j).comp T.restrict := by
    apply torus_map_ext
    intro k
    rw [coordinateTangentMap_comp,coordinateTangentMap_comp, LieHom.comp_apply,
      LieHom.comp_apply, restrictTorus_tangent, R.tangent, T.tangent]
    dsimp only [j]
    rw [he]
  rw [← R.full_rotation i, ← T.full_rotation i]
  apply AlgHom.ext
  intro x
  refine (AlgHom.congr_fun (restrictTorus_halfTurn j ()) (R.restrict x)).symm.trans
    (Eq.trans ?_ (AlgHom.congr_fun (restrictTorus_halfTurn j ()) (T.restrict x)))
  exact congrArg (halfTurn ()) (DFunLike.congr_fun hh x)

theorem integral_planes_of_rotation {e : Basis ι ℂ (Dual ℂ D.h)}
    (R : SpinTorus D b) (hz : R.z = Bialgebra.counitAlgHom ℂ (ℂ ⊗[ℝ] A₀))
    (h : ∀ i j, j ≠ i → e j (b i) = 0) (hi : ∀ i, e i (b i) = 1 ∨ e i (b i) = -1) :
    IntegralDatum.IntegralPlanes D e := by
  intro c T i h' hi'
  have hep : c i = b i ∨ c i = - b i := by
    have hd : e i (c i) = e i (b i) ∨ e i (c i) = -e i (b i) := by
      rcases hi i with hc|hc <;> rcases hi' with hd|hd <;> simp [hc,hd]
    rcases hd with hd|hd
    · left
      apply (Module.evalEquiv ℂ D.h).injective
      apply e.ext
      intro j
      change e j (c i) = e j (b i)
      by_cases he : j = i
      · subst j; exact hd
      rw [h' _ he,h i j he]
    right
    apply (Module.evalEquiv ℂ D.h).injective
    apply e.ext
    intro j
    change e j (c i) = e j (-b i)
    rw [map_neg]
    by_cases he : j = i
    · subst j; exact hd
    rw [h' _ he,h i j he,neg_zero]
  rcases hep with eq|eq
  · exact (same_full_turn T R i eq).trans hz
  exact (same_full_turn T (SpinTorus.reorient (fun _ ↦ true) R) i
    (by rw [SpinTorus.orientedBasis_apply]; exact eq)).trans hz

theorem integral_planes_signed {a b' ε δ : ℕ}
    {l : Basis (Fin a ⊕ Fin b') ℂ D.h} (s : PlaneSigns a b' ε δ)
    (R : SpinTorus D l) (hz : R.z = Bialgebra.counitAlgHom ℂ (ℂ ⊗[ℝ] A₀)) :
    IntegralDatum.IntegralPlanes D (s.basis l.dualBasis) := by
  apply integral_planes_of_rotation R hz
  · intro i j h
    rw [PlaneSigns.apply]
    simp [h, Ne.symm h]
  intro i
  rw [PlaneSigns.apply]
  cases i <;> simp only [PlaneSigns.units,Sum.elim_inl,Sum.elim_inr,RowSigns.unit] <;>
    split <;> simp [Units.smul_def]

#print axioms integral_planes_signed
end ClassicalFPP.SectionSix
