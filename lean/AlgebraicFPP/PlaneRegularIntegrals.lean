import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneClosedIntegrals

/-! The normalized integral comparison on an arbitrary ray in a real slice. -/
noncomputable section
open CategoryTheory Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven.Axes
attribute [local instance 100] LieRing.ofAssociativeRing

open SectionSeven.SignedOrder
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]
namespace SplitMatrices
variable (F : SplitMatrices P r J)
local notation "G" => ℂ ⊗[ℝ] g
local notation "κ" => killingForm ℂ (G)

open SectionFour SectionSeven
variable [P.pairCoordinates.Presentation] {B m : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing m] [LieAlgebra ℂ m]
  {N : GKCoordinates B m} [N.Presentation] {Z : Representations.{0} N}
  {D : PlaneFlags P N (Fin r → ℂ) r}
  {F} (L : F.ClosedIntegrals (D.seriesEvaluation Z))
  {ν ξ : Dual ℂ (Fin r → ℂ)} {e : Ray → Fin r → ℝ} {k : ℝ}

open PlaneFlags
theorem ClosedIntegrals.on_coroots
    (h : ∀ t, affineParameter ν ξ t = parameter (k:ℂ) (e t)) :
    F.OnCoroots k e (D.onLine Z ν ξ L.family) (D.eval Z ν ξ) where
  regular := by
    intro t a b hp β hβ ha hb
    change 0 ≤ (affineParameter ν ξ t (fun i ↦ (corootOf β i:ℂ))).re
    rw [hβ.restrict_coroot (h t),Complex.ofReal_re]
    exact hp β hβ ha hb
  same := by
    intro t u a b ht hu he
    apply L.same (affineParameter ν ξ t) (affineParameter ν ξ u) a b ht hu
    intro β hβ ha hb
    rw [hβ.restrict_coroot (h t),hβ.restrict_coroot (h u),he _ hβ ha hb]

theorem ClosedIntegrals.planes (x : Fin r → ℝ) (I : Finset (Fin r)) :
    F.OnCoroots 2 (SignedOrder.line x I)
      (D.onLine Z (parameter 2 x) (parameter 2 (slope I)) L.family)
      (D.eval Z (parameter 2 x) (parameter 2 (slope I))) := by
  apply L.on_coroots
  intro t
  rw [affineParameter,parameter_motion,Complex.ofReal_ofNat]

#print axioms ClosedIntegrals.planes
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
