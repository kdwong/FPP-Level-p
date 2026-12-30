import AlgebraicFPP.Symplectic.PositiveFactorMap
import ClassicalFPP.SectionFourLeviPositiveTrace

/-! Restriction of the half-sum of positive Levi roots to a direct factor. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.SectionFour
open scoped Matrix TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1080000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.PolarRestriction
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ B : Type} {g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "j" => LieSubalgebra.inclusion Q.cartan_le_levi
local notation "N" => Q.leviPositiveRootSubalgebra

theorem positive_stable (H : Q.C.h) (x : N) : ⁅(j) H,x.val⁆ ∈ N := by
  refine positive_span Q ((N).toSubmodule.comap (LieAlgebra.ad ℂ Q.l ((j) H))) ?_ x
  intro χ y hy hχ
  change ⁅(j) H,y⁆ ∈ N
  rw [hy]
  exact (N).smul_mem _ (positive_eigenvector Q χ y hy hχ)

def positiveAction (H : Q.C.h) : Module.End ℂ N :=
  ((LieAlgebra.ad ℂ Q.l ((j) H)).comp (N).incl.toLinearMap).codRestrict (N).toSubmodule
    (positive_stable Q H)

variable {A₁ B₁ : Type} {g₁ : Type} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [LieRing g₁] [LieAlgebra ℝ g₁] [FiniteDimensional ℝ g₁] [IsSemisimple ℝ g₁]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₁)] [CommRing B₁] [HopfAlgebra ℂ B₁]
  {P₁ : CartanPair A₁ g₁} (Q₁ : ProperThetaStableParabolic P₁ B₁)

variable {S : Type} [LieRing S] [LieAlgebra ℂ S] (e : (Q₁.l × S) ≃ₗ⁅ℂ⁆ Q.l)
local notation "j₁" => LieSubalgebra.inclusion Q₁.cartan_le_levi
local notation "N₁" => Q₁.leviPositiveRootSubalgebra
local notation "f" => e.toLieHom.comp (LieHom.inl ℂ Q₁.l S)
local notation "pr" => (LieHom.fst ℂ Q₁.l S).comp e.symm.toLieHom

/-- The action of the first Cartan on the complementary factor
vanishes. Thus equality of the two positive half-sums follows from
cyclic invariance of the trace. -/
theorem rho_factor (i : Q₁.C.h →ₗ⁅ℂ⁆ Q.C.h) (hi : (j).comp i = (f).comp (j₁))
    (hNi : ∀ x : N₁, e (x.val,0) ∈ N)
    (hNr : ∀ x : N, (e.symm x.val).1 ∈ N₁) (H : Q₁.C.h) :
    Q.rhoL (i H) = Q₁.rhoL H := by
  let J : N₁ →ₗ[ℂ] N :=
    ((f).toLinearMap.comp (N₁).incl.toLinearMap).codRestrict (N).toSubmodule hNi
  let R : N →ₗ[ℂ] N₁ :=
    ((pr).toLinearMap.comp (N).incl.toLinearMap).codRestrict (N₁).toSubmodule hNr
  have hRJ : R.comp J = LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (e.symm (e (x.val, 0))).1 = x.val
    rw [e.symm_apply_apply]
  let T := positiveAction Q₁ H
  let A : Module.End ℂ N := J.comp (T.comp R)
  have hA (x : N) : (A x : Q.l) = ⁅(j) (i H),(x : Q.l)⁆ := by
    apply e.symm.injective
    have he : (j) (i H) = e ((j₁) H,0) := DFunLike.congr_fun hi H
    change e.symm (e ((T (R x)).val,0)) = e.symm ⁅(j) (i H),(x : Q.l)⁆
    rw [he,LieEquiv.map_lie,e.symm_apply_apply,e.symm_apply_apply]
    exact Prod.ext rfl (zero_lie _).symm
  have ht : LinearMap.trace ℂ N A = LinearMap.trace ℂ N₁ T := by
    change LinearMap.trace ℂ N ((J.comp T).comp R) = _
    rw [LinearMap.trace_comp_comm' R (J.comp T),← LinearMap.comp_assoc,hRJ,LinearMap.id_comp]
  rw [leviPositive_half_trace Q (i H) A (fun x ↦ congrArg Subtype.val (hA x)),ht]
  exact (leviPositive_half_trace Q₁ H T (fun _ ↦ rfl)).symm

end ClassicalFPP.PolarRestriction
