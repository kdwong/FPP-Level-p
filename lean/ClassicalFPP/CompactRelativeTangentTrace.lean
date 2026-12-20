import ClassicalFPP.RelativeExteriorPair
import Mathlib.LinearAlgebra.Trace

noncomputable section

namespace ClassicalFPP.LieCochain

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  (H : LieSubalgebra ℂ g)

local notation "W" => g ⧸ H.toSubmodule
local notation "q" => H.toSubmodule.mkQ

/-- The adjoint traces on a subalgebra and its quotient add to the ambient adjoint trace. -/
theorem trace_quotientAdjoint_add (x : H) :
    LinearMap.trace ℂ H (LieAlgebra.ad ℂ H x) +
      LinearMap.trace ℂ (W) (quotientAdjointLieHom H x) =
        LinearMap.trace ℂ g (LieAlgebra.ad ℂ g (x : g)) := by
  obtain ⟨s, hsection⟩ := (q).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr H.toSubmodule.mkQ_surjective)
  have hs (v : W) : q (s v) = v := LinearMap.congr_fun hsection v
  let p := H.toSubmodule.subtype
  let r : g →ₗ[ℂ] H :=
    (LinearMap.id - s.comp q).codRestrict H.toSubmodule (fun y ↦ by
      refine H.toSubmodule.ker_mkQ.le (LinearMap.mem_ker.mpr ?_)
      change q (y - s (q y)) = 0
      rw [map_sub, hs, sub_self])
  let A : Module.End ℂ g := LieAlgebra.ad ℂ g (x : g)
  have hsplit : p.comp r + s.comp q = LinearMap.id := by
    ext y
    change y - s (q y) + s (q y) = y
    exact sub_add_cancel _ _
  have hr : r.comp (A.comp p) = LieAlgebra.ad ℂ H x := by
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    change ⁅(x : g), (y : g)⁆ - s (q ⁅(x : g), (y : g)⁆) = ⁅(x : g), (y : g)⁆
    rw [show q ⁅(x : g), (y : g)⁆ = 0 from
      LinearMap.mem_ker.mp (H.toSubmodule.ker_mkQ.ge (H.lie_mem x.property y.property)), map_zero, sub_zero]
  have hq : (q).comp (A.comp s) = quotientAdjointLieHom H x := by
    apply LinearMap.ext
    intro y
    change q ⁅(x : g), s y⁆ = quotientAdjointLieHom H x y
    simpa only [hs] using (show q ⁅(x : g), s y⁆ = quotientAdjointLieHom H x (q (s y)) from rfl)
  change _ = LinearMap.trace ℂ g A
  calc
    _ = LinearMap.trace ℂ g ((A.comp p).comp r) +
        LinearMap.trace ℂ g ((A.comp s).comp q) := by
      rw [LinearMap.trace_comp_comm' r (A.comp p), LinearMap.trace_comp_comm' q (A.comp s), hr, hq]
    _ = LinearMap.trace ℂ g (A.comp (p.comp r + s.comp q)) := by
      rw [LinearMap.comp_add, map_add, LinearMap.comp_assoc, LinearMap.comp_assoc]
    _ = _ := by rw [hsplit, LinearMap.comp_id]

end ClassicalFPP.LieCochain

