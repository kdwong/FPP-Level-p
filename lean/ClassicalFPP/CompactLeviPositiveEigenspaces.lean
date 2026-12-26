import ClassicalFPP.CompactParabolicHighestWeight
import ClassicalFPP.LeviCartanTriangular

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B} {D : CompactWeightData P}
  (C : BottomLayerCartan D Q)

local notation "K" => P.k
local notation "L" => Q.l.comap P.k.incl
local notation "N₊" => positiveRootSubalgebra D.h D.positiveElement

/-- Each element of the positive compact Levi subalgebra is a sum of
strictly positive adjoint eigenvectors for the compact positive element. -/
theorem compactLeviPositive_le_eigenspaces :
    ((N₊).comap (L).incl).toSubmodule ≤
      ⨆ z ∈ {z : ℂ | 0 < z.re},
        (LieAlgebra.ad ℂ L (C.compactCartanIntoLevi D.positiveElement)).eigenspace z := by
  let H := C.compactCartanIntoLevi D.positiveElement
  have hinc : D.h ≤ (L).incl.range := fun x hx ↦ ⟨C.compactCartanIntoLevi ⟨x, hx⟩, rfl⟩
  have hn := negativeRoot_comap_le_eigenspaces D.h (-D.positiveElement) (L).incl
    Subtype.val_injective hinc (fun a x hx ↦ C.compactRootSpace_lie_eq_smul a hx (-D.positiveElement))
    (-H) (by rfl)
  have hn' : ((N₊).comap (L).incl).toSubmodule ≤
      ⨆ a : {a : Module.Dual ℂ D.h // 0 < (a (-D.positiveElement)).re},
        (LieAlgebra.ad ℂ L (-H)).eigenspace (-a.1 (-D.positiveElement)) := by
    simpa only [neg_neg] using hn
  refine hn'.trans (iSup_le fun a x hx ↦ ?_)
  apply Submodule.mem_iSup_of_mem (a.1 (-D.positiveElement))
  apply Submodule.mem_iSup_of_mem a.property
  apply Module.End.mem_eigenspace_iff.mpr
  have he : ⁅-H, x⁆ = (-a.1 (-D.positiveElement)) • x := Module.End.mem_eigenspace_iff.mp hx
  rw [neg_lie, neg_smul, neg_inj] at he
  exact he

end ClassicalFPP.BottomLayerCartan
