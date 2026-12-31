import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSmallShifts
import AlgebraicFPP.PlanePositiveKernel
import AlgebraicFPP.PlaneGroupSeparation

/-! Separation by the compact translates of the positive strings. -/
noncomputable section
open Module Representation ClassicalFPP.SpinClifford
open ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 515000
set_option maxRecDepth 2300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.PlaneFibre
open PlaneRotation LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
variable {r : ℕ} {l : Fin r → ℕ}
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {g : Type} [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates B g} [P.Presentation]
  (Z : Representations.{0} P)
  {M V X R : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup R] [Module ℂ R]
  {A G : Type} [Fintype A] [Group G]
  {F : CliffordAlgebra (form A) →ₐ[ℂ] End ℂ X}
  {e : PairedAxes r A} {θ : ℂ} {δ : Representation ℂ G R}
  {u : V} {b : V →ₗ[ℂ] X →ₗ[ℂ] M} {H : Fin r → End ℂ V}
  {c : TauCeti.Comodule ℂ B M}
  (J : PlaneFibre l u F e θ δ b H c Z.coaction)

theorem separates_positive (hl : ∀ i, 2 ≤ l i) (hZ : Z.IsIrreducible) (hn : J.pr 1 0 ≠ 0)
    (k : Fin r → g) (hk : ∀ i, rowAction Z.coaction (J.rotation i) = Z.action (k i))
    (hs : SmallShifts k) (v : Z.V) (hv : v ≠ 0) :
    ∃ (p : B →ₐ[ℂ] ℂ) (n : Fin r → ℕ), J.pr 1 n (atPoint p Z.coaction v) ≠ 0 := by
  refine Z.separates_of_lie_kernel (J.pr 1) hZ 0 hn ?_ v hv
  intro x hx X n
  let U := LinearMap.ker ((J.pr 1 n) ∘ₗ
    (LinearMap.applyₗ (R := ℂ) x) ∘ₗ Z.action.toLinearMap)
  change X ∈ U
  suffices U = ⊤ by rw [this]; trivial
  apply hs
  intro Y _ w hw he
  let T := fun i ↦ rowAction Z.coaction (J.rotation i)
  let π := fun t : (Fin r → ℤˣ) × (Fin r → ℕ) ↦ J.pr t.1 t.2
  have hsep : ∀ y, (∀ t, π t y = 0) → y = 0 :=
    fun y hy ↦ J.separate y fun a d ↦ hy (a,d)
  have hp : ∀ t i y, π t (T i y) = spectrum l t i • π t y := fun t i ↦ J.weight i t.1 t.2
  refine positive_kernel_stable l T π (orbit Z.coaction J.rotation) hsep hp hl
    (Z.action Y) w hw ?_ x hx n
  intro i
  dsimp only [T]
  rw [hk,←LieHom.map_lie,he,map_smul]

#print axioms separates_positive
end ClassicalFPP.SectionSeven.PlaneFibre
