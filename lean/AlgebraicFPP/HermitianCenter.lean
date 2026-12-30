import AlgebraicFPP.HCForms
import ClassicalFPP.InducedSesquilinear
import ClassicalFPP.RealInfinitesimalCharacter

/-! The infinitesimal character of a representation admitting a
nondegenerate Hermitian form commutes with the adjoint involution. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra LieModule Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
open scoped TensorProduct ComplexConjugate Classical
set_option autoImplicit false
set_option maxRecDepth 3100
set_option maxHeartbeats 410000
set_option quotPrecheck false

namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} [ρP : P.pairCoordinates.Presentation]

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "Umap" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "σ" => complexificationConjugation g
local notation "adj" => complexEnvelopingAdjoint g
local notation "θ" => complexificationLieEquiv P.theta

def centralAdjoint (z : Subalgebra.center ℂ (U 𝔤)) : Subalgebra.center ℂ (U 𝔤) :=
  ⟨adj z.val, by
    apply Subalgebra.mem_center_iff.mpr
    intro u
    have h := congrArg (complexEnvelopingAdjoint g)
      (Subalgebra.mem_center_iff.mp z.property (adj u))
    rw [complexEnvelopingAdjoint_mul, complexEnvelopingAdjoint_mul,
      complexEnvelopingAdjoint_involutive] at h
    exact h.symm⟩

omit [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)] in
@[simp] theorem centralAdjoint_involutive (z : Subalgebra.center ℂ (U 𝔤)) :
    centralAdjoint (centralAdjoint z) = z :=
  Subtype.ext (complexEnvelopingAdjoint_involutive g z.val)

omit [IsKilling ℂ (ℂ ⊗[ℝ] g)] in
theorem ABPTV.InvariantHermitianForm.centralAdjoint_character
    {X : HC.{0} ρP.pair} (H : ABPTV.InvariantHermitianForm ρP X) (hH : H.Nondegenerate)
    [Nontrivial X.obj.V] {χ : Subalgebra.center ℂ (U 𝔤) →ₐ[ℂ] ℂ}
    (hχ : HasInfinitesimalCharacter X.obj.lieAction χ) (z : Subalgebra.center ℂ (U 𝔤)) :
    χ (centralAdjoint z) = conj (χ z) := by
  obtain ⟨v,hv⟩ := exists_ne (0 : X.obj.V)
  obtain ⟨w,hw⟩ : ∃ w, H.toForm v w ≠ 0 := by
    by_contra! h
    exact hv (hH.1 v h)
  have h := sesquilinear_envelopingAdjoint_of_real_invariance X.obj.lieAction X.obj.lieAction
    H.toForm H.property.2.2 z.val v w
  change H.toForm (lift ℂ X.obj.lieAction z.val v) w =
    H.toForm v (lift ℂ X.obj.lieAction (centralAdjoint z).val w) at h
  rw [hχ z v,hχ (centralAdjoint z) w,map_smulₛₗ,map_smul,
    LinearMap.smul_apply,smul_eq_mul,smul_eq_mul] at h
  exact mul_right_cancel₀ hw h.symm

end ClassicalFPP
