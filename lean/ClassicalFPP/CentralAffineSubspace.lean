import ClassicalFPP.CentralOrbitProduct
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The common zero locus of central relations on an affine family of Cartan parameters. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.PositiveCartan
attribute [local instance 100] LieRing.ofAssociativeRing
open LieAlgebra UniversalEnvelopingAlgebra

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  (C : PositiveCartan g)
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "R" => C.rootSystem
local notation "W" => C.rootSystem.weylGroup
local notation "E" w:arg => RootPairing.Equiv.weightEquiv C.rootSystem C.rootSystem (Subtype.val (w : W))

/-- If every central relation on a set of parameters also vanishes at
$\nu$, then the orbit of $\nu$ meets every affine subspace containing
the given set. The linear subspace $S$ is the space of directions. -/
theorem central_affine_subspace {I : Type*} (ξ : I → Module.Dual ℂ C.h)
    (a : Module.Dual ℂ C.h) (S : Submodule ℂ (Module.Dual ℂ C.h))
    (ha : ∀ i, ξ i - a ∈ S)
    (ν : Module.Dual ℂ C.h)
    (hν : ∀ z : C.Center, (∀ i, C.centralCharacter (ξ i) z = 0) → C.centralCharacter ν z = 0) :
    ∃ w : W, (E w) ν - a ∈ S := by
  classical
  letI : Finite (W) := RootPairing.finite_weylGroup (R)
  by_contra! hn
  let f (w : W) := (E w) ν - a
  have havoid (w : W) : ∃ X ∈ S.dualCoannihilator, f w X ≠ 0 := by
    by_contra! hz
    have h : f w ∈ S.dualCoannihilator.dualAnnihilator :=
      (Submodule.mem_dualAnnihilator _).mpr hz
    rw [Subspace.dualCoannihilator_dualAnnihilator_eq] at h
    exact hn w h
  obtain ⟨X,hX,hf⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists
    S.dualCoannihilator f havoid
  obtain ⟨z,hz⟩ := C.exists_central_orbit_product X (a X)
  have hzero (i : I) : C.centralCharacter (ξ i) z = 0 := by
    apply (hz _).mpr
    refine ⟨1,?_⟩
    change ξ i X = a X
    exact sub_eq_zero.mp ((Submodule.mem_dualCoannihilator _).mp hX _ (ha i))
  obtain ⟨w,hw⟩ := (hz ν).mp (hν z hzero)
  exact hf w (sub_eq_zero.mpr hw)

end ClassicalFPP.PositiveCartan
