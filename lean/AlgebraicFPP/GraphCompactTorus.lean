import SharedGK.Modules.Basic
import AlgebraicFPP.GraphSpinTorus
import AlgebraicFPP.CompactTorusLattice

noncomputable section
open Module LieAlgebra Langlands.LinearAlgebraicGroups
open ClassicalFPP.RationalComodule ClassicalFPP.SectionSeven WithConv
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 2500
set_option quotPrecheck false

namespace ClassicalFPP.ABPTV.Inflation

variable {A B g I : Type} [Fintype I] [DecidableEq I] [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} (p : Inflation A B)
  {D : CompactWeightData P} {e : Basis I ℂ D.h}


local notation "T" => DiagonalLaurentCoordinate I


/-- A torus with the specified period on the quotient has the same
period upstairs whenever its map of coordinate rings factors through
the covering group. -/
theorem compact_torus_of_lift {c : ℂ} (R : CompactTorusMap D e c)
    (u : (ℂ ⊗[ℝ] B) →ₐc[ℂ] (T)) (hu : u.comp p.pullℂ = R.restrict) :
    Nonempty (CompactTorusMap (p.weights D) e c) := by
  refine ⟨⟨u,?_⟩⟩
  intro i
  have he (Y) : coordinateTangentMap p.pullℂ Y = p.tangent Y :=
    tangentFunctional_injective ((coordinateTangentMap_functional _ _).trans (p.differential Y))
  have hinj : Function.Injective (coordinateTangentMap p.pullℂ) := by
    intro x y h
    rw [he,he] at h
    exact p.tangent.injective h
  apply hinj
  rw [map_smul]
  have ht := congrArg (fun v ↦ coordinateTangentMap v (diagonalLaurentTangent i)) hu
  rw [coordinateTangentMap_comp,LieHom.comp_apply,R.tangent] at ht
  exact ht.trans (congrArg (c • ·) (tangent_to_quotient (P := P) p (e i))).symm

end ClassicalFPP.ABPTV.Inflation
