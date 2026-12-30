import SharedGK.Modules.Basic
import AlgebraicFPP.TransportCompactWeights
import ClassicalFPP.CartanRootHalfSumTransport

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 360000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing

open LieModule RationalComodule
open scoped Classical

namespace CompactWeightData
variable {A B g h : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [IsSemisimple ℝ h]
  {P : CartanPair A g} {Q : CartanPair B h} (D : CompactWeightData Q)
  {H : LieSubalgebra ℂ P.k} [H.IsCartanSubalgebra] (t : CartanTransport D.h H)

variable [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  (hs : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
local notation "W" => D.transported t hs

theorem restrictWeight_rho :
    D.restrictWeight t (W).rho = D.rho := by
  let p : D.h.root → Prop := fun α ↦ 0 < (α.val D.positiveElement).re
  let q : H.root → Prop := fun β ↦ 0 < (β.val (t.e D.positiveElement)).re
  have eq : q = fun β ↦ p (t.roots.symm β) := by
    ext β
    obtain ⟨α,rfl⟩ := t.roots.surjective β
    rw [Equiv.symm_apply_apply]
    change 0 < (α.val (t.e.symm (t.e D.positiveElement))).re ↔ _
    rw [LieEquiv.symm_apply_apply]
  change D.restrictWeight t (SectionSix.cartanRootHalfSum H q) = SectionSix.cartanRootHalfSum D.h p
  rw [eq]
  apply cartanRootHalfSum_weightEquiv H D.h (D.restrictWeight t) t.roots.symm
  intro β
  obtain ⟨α,rfl⟩ := t.roots.surjective β
  rw [Equiv.symm_apply_apply]
  exact (D.restrictWeight_root t α).symm

theorem cost_transported (μ : Module.Dual ℂ H) :
    (W).cost μ = D.cost (D.restrictWeight t μ) := by
  let f := D.restrictWeight t
  have shift (ρ : Module.Dual ℂ H) (hρ : f ρ = D.rho) :
      f (μ + 2 • ρ) = f μ + 2 • D.rho := by
    rw [map_add,map_nsmul,hρ]
  exact congrArg (fun ν ↦ D.weightForm ν ν) (shift (W).rho (D.restrictWeight_rho t hs))

end CompactWeightData
end ClassicalFPP
