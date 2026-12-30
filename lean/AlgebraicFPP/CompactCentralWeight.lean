import ClassicalFPP.CompactCharacterHighest

/-! The differential of the center of the compact Lie algebra on any simple compact type. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

open LieAlgebra RationalComodule
open scoped TensorProduct
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} [P.pairCoordinates.Presentation] {D : CompactWeightData P}
  {τ : CompactType A} {μ : Module.Dual ℂ D.h}
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
  (hK : ∀ a : ℂ ⊗[ℝ] A, a * a = a → a = 0 ∨ a = 1)
  (hτ : D.IsHighestWeight τ μ)

include hA hK hτ in
theorem compact_central_weight (H : D.h) (hc : ∀ Y : P.k, ⁅H.val,Y⁆ = 0)
    (v : Fin τ.dim → ℂ) : P.compactRationalAction τ.action H.val v = μ H • v := by
  let T := P.compactTypeGKModule hA τ
  let a : P.k →ₗ⁅ℂ⁆ Module.End ℂ (Fin τ.dim → ℂ) := P.compactRationalAction τ.action
  let _ : LieRingModule P.k (Fin τ.dim → ℂ) := LieRingModule.compLieHom _ a
  let _ : LieModule ℂ P.k (Fin τ.dim → ℂ) := LieModule.compLieHom _ a
  let _ : LieModule.IsIrreducible ℂ P.k (Fin τ.dim → ℂ) :=
    P.compactType_lieIrreducible_of_connected hA T hK (P.compactTypeGKModule_irreducible hA τ)
  have comm (Y : P.k) : a H.val * a Y = a Y * a H.val := by
    apply sub_eq_zero.mp
    change ⁅a H.val,a Y⁆ = 0
    rw [← LieHom.map_lie,hc,map_zero]
  let S : LieSubmodule ℂ P.k (Fin τ.dim → ℂ) :=
    { (a H.val).eigenspace (μ H) with
      lie_mem := by
        intro Y w hw
        apply Module.End.mem_eigenspace_iff.mpr
        change a H.val (a Y w) = μ H • a Y w
        rw [← Module.End.mul_apply,comm,Module.End.mul_apply,
          Module.End.mem_eigenspace_iff.mp hw,map_smul] }
  obtain ⟨u,hu,hw,_⟩ := (P.compactTypeGKModule_highest_iff hA D τ μ).mp hτ
  have huS : u ∈ S := Module.End.mem_eigenspace_iff.mpr (hw H)
  have hS : S = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top S).resolve_left fun hbot ↦
    hu (by simpa only [hbot,LieSubmodule.mem_bot] using huS)
  exact Module.End.mem_eigenspace_iff.mp (show v ∈ S by rw [hS]; trivial)

end ClassicalFPP.ABPTV
