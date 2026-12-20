import ClassicalFPP.SectionFourZeroFactorPositive
import ClassicalFPP.SectionFourPositiveRootTrace

/-! The actual positive Levi half-sum on the residual symplectic factor. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour
attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

private theorem trace_retract {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (J : V →ₗ[ℂ] W) (R : W →ₗ[ℂ] V) (hRJ : R.comp J = LinearMap.id)
    (B : Module.End ℂ V) :
    LinearMap.trace ℂ W (J.comp (B.comp R)) = LinearMap.trace ℂ V B := by
  change LinearMap.trace ℂ W ((J.comp B).comp R) = _
  rw [LinearMap.trace_comp_comm' R (J.comp B), ← LinearMap.comp_assoc, hRJ, LinearMap.id_comp]

section PositiveFactor

universe a g
variable {A₀ B₀ : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B₀] [HopfAlgebra ℂ B₀]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B₀)
  {L S : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L]
  [LieRing S] [LieAlgebra ℂ S]
  (C₀ : PositiveCartan L) (eL : (L × S) ≃ₗ⁅ℂ⁆ Q.l) (i : C₀.h →ₗ⁅ℂ⁆ Q.C.h)

local notation "N₀" => positiveRootSubalgebra C₀.h C₀.positiveElement

/-- The Levi half-sum restricts to the positive half-sum on a direct
factor whenever inclusion and projection preserve the positive algebras. -/
theorem positiveFactor_rhoL
    (hi : (LieSubalgebra.inclusion Q.cartan_le_levi).comp i =
      (eL.toLieHom.comp (LieHom.inl ℂ L S)).comp C₀.h.incl)
    (hNi : ∀ x : N₀, eL (x.val, 0) ∈ Q.leviPositiveRootSubalgebra)
    (hNr : ∀ x : Q.leviPositiveRootSubalgebra, (eL.symm x.val).1 ∈ N₀)
    (H : C₀.h) : Q.rhoL (i H) = C₀.rho H := by
  let jL := LieSubalgebra.inclusion (Q).cartan_le_levi
  let fL := eL.toLieHom.comp (LieHom.inl ℂ L S)
  let prL := (LieHom.fst ℂ L S).comp eL.symm.toLieHom
  let J : N₀ →ₗ[ℂ] (Q).leviPositiveRootSubalgebra :=
    (fL.toLinearMap.comp (N₀).incl.toLinearMap).codRestrict
      (Q).leviPositiveRootSubalgebra.toSubmodule hNi
  let R : (Q).leviPositiveRootSubalgebra →ₗ[ℂ] N₀ :=
    (prL.toLinearMap.comp (Q).leviPositiveRootSubalgebra.incl.toLinearMap).codRestrict
      (N₀).toSubmodule hNr
  have hRJ : R.comp J = LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (eL.symm (eL (x.val, 0))).1 = x.val
    rw [LieEquiv.symm_apply_apply]
  let U : LieSubmodule ℂ (C₀).h L :=
    ⨆ χ : Module.Dual ℂ (C₀).h, ⨆ (_ : 0 < (χ (C₀).positiveElement).re),
      rootSpace (C₀).h (χ : (C₀).h → ℂ)
  let B : Module.End ℂ N₀ := (LieAlgebra.ad ℂ L H.val).restrict
    (show Set.MapsTo (LieAlgebra.ad ℂ L H.val) (N₀).toSubmodule (N₀).toSubmodule
      from fun x hx ↦ U.lie_mem hx)
  have hB (x : N₀) : (B x : L) = ⁅H.val, x.val⁆ := rfl
  let A : Module.End ℂ (Q).leviPositiveRootSubalgebra := J.comp (B.comp R)
  have hA (x : (Q).leviPositiveRootSubalgebra) :
      ((A x : Q.l) : ℂ ⊗[ℝ] g₀) = ⁅(i H).val, (x.val : ℂ ⊗[ℝ] g₀)⁆ := by
    have he : (A x : Q.l) = ⁅jL (i H), x.val⁆ := by
      apply eL.symm.injective
      have hj : jL (i H) = eL (H.val, 0) := DFunLike.congr_fun hi H
      change eL.symm (eL ((B (R x)).val, 0)) =
        eL.symm ⁅jL (i H), x.val⁆
      rw [hj, LieEquiv.map_lie, LieEquiv.symm_apply_apply, LieEquiv.symm_apply_apply]
      exact Prod.ext (hB (R x)) (zero_lie _).symm
    exact congrArg Subtype.val he
  have ht : LinearMap.trace ℂ (Q).leviPositiveRootSubalgebra A = LinearMap.trace ℂ N₀ B := by
    exact trace_retract J R hRJ B
  calc
    _ = (1 / 2 : ℂ) * LinearMap.trace ℂ (Q).leviPositiveRootSubalgebra A :=
      leviPositive_half_trace (Q) _ A hA
    _ = (1 / 2 : ℂ) * LinearMap.trace ℂ N₀ B := congrArg (fun z : ℂ ↦ (1 / 2 : ℂ) * z) ht
    _ = _ := (positiveRoot_half_trace (C₀) H B hB).symm

end PositiveFactor

section PositiveLeviFactor

universe a₁ a₂ g₁ g₂
variable {A₁ B₁ : Type a₁} {g₁ : Type g₁} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [LieRing g₁] [LieAlgebra ℝ g₁] [FiniteDimensional ℝ g₁] [IsSemisimple ℝ g₁]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₁)] [CommRing B₁] [HopfAlgebra ℂ B₁]
  {P₁ : CartanPair A₁ g₁} (Q₁ : ProperThetaStableParabolic P₁ B₁)
variable {A₂ B₂ : Type a₂} {g₂ : Type g₂} [CommRing A₂] [HopfAlgebra ℝ A₂]
  [LieRing g₂] [LieAlgebra ℝ g₂] [FiniteDimensional ℝ g₂] [IsSemisimple ℝ g₂]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₂)] [CommRing B₂] [HopfAlgebra ℂ B₂]
  {P₂ : CartanPair A₂ g₂} (Q₂ : ProperThetaStableParabolic P₂ B₂)
  {S : Type*} [LieRing S] [LieAlgebra ℂ S]
  (E : (Q₁.l × S) ≃ₗ⁅ℂ⁆ Q₂.l) (i : Q₁.C.h →ₗ⁅ℂ⁆ Q₂.C.h)

local notation "N₁" => Q₁.leviPositiveRootSubalgebra
local notation "N₂" => Q₂.leviPositiveRootSubalgebra
local notation "j₁" => LieSubalgebra.inclusion Q₁.cartan_le_levi
local notation "j₂" => LieSubalgebra.inclusion Q₂.cartan_le_levi

/-- The positive Levi half-sum restricts to that of an actual direct
Levi factor. The adjoint action of its Cartan on the other factor is
zero. -/
theorem positiveLeviFactor_rhoL
    (hi : (j₂).comp i = (E.toLieHom.comp (LieHom.inl ℂ Q₁.l S)).comp (j₁))
    (hNi : ∀ x : N₁, E (x.val, 0) ∈ N₂)
    (hNr : ∀ x : N₂, (E.symm x.val).1 ∈ N₁)
    (H : Q₁.C.h) : Q₂.rhoL (i H) = Q₁.rhoL H := by
  let f := E.toLieHom.comp (LieHom.inl ℂ Q₁.l S)
  let pr := (LieHom.fst ℂ Q₁.l S).comp E.symm.toLieHom
  let J : N₁ →ₗ[ℂ] N₂ := (f.toLinearMap.comp (N₁).incl.toLinearMap).codRestrict
    (N₂).toSubmodule hNi
  let R : N₂ →ₗ[ℂ] N₁ := (pr.toLinearMap.comp (N₂).incl.toLinearMap).codRestrict
    (N₁).toSubmodule hNr
  have hRJ : R.comp J = LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (E.symm (E (x.val, 0))).1 = x.val
    rw [LieEquiv.symm_apply_apply]
  have hB : Set.MapsTo (LieAlgebra.ad ℂ Q₁.l ((j₁) H))
      (N₁).toSubmodule (N₁).toSubmodule := by
    intro x hx
    let U : LieSubmodule ℂ Q₁.C.h (ℂ ⊗[ℝ] g₁) :=
      ⨆ χ : Module.Dual ℂ Q₁.C.h, ⨆ (_ : 0 < (χ Q₁.C.positiveElement).re),
        rootSpace Q₁.C.h (χ : Q₁.C.h → ℂ)
    change ⁅H.val, x.val⁆ ∈ U
    exact U.lie_mem (show x.val ∈ U from hx)
  let B := (LieAlgebra.ad ℂ Q₁.l ((j₁) H)).restrict hB
  let A := J.comp (B.comp R)
  have hA (x : N₂) : (A x).val = ⁅(j₂) (i H), x.val⁆ := by
    apply E.symm.injective
    rw [show (j₂) (i H) = E ((j₁) H, 0) from DFunLike.congr_fun hi H]
    change E.symm (E (⁅(j₁) H, (E.symm x.val).1⁆, 0)) =
      E.symm ⁅E ((j₁) H, 0), x.val⁆
    rw [LieEquiv.map_lie, LieEquiv.symm_apply_apply, LieEquiv.symm_apply_apply]
    exact Prod.ext rfl (zero_lie _).symm
  calc
    _ = (1 / 2 : ℂ) * LinearMap.trace ℂ N₂ A :=
      leviPositive_half_trace Q₂ (i H) A (fun x ↦ congrArg Subtype.val (hA x))
    _ = (1 / 2 : ℂ) * LinearMap.trace ℂ N₁ B := by rw [trace_retract J R hRJ B]
    _ = _ := (leviPositive_half_trace Q₁ H B (fun _ ↦ rfl)).symm

end PositiveLeviFactor

variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
local notation "c" => signedContent μ
local notation "r" => (contentLevelIndexSet c 0).card
local notation "Q" => originalContentParabolic n μ hμ hc
local notation "C₀" => originalLowestPositiveCartan r (zeroContentFibreWeight μ)
  (zeroContentFibreWeight_antitone μ hμ)

/-- The fine Levi half-sum restricts to the prescribed positive half-sum
of the same original residual symplectic factor. -/
theorem zeroFactor_rhoL (H : originalNativeFullCartan r) :
    (Q).rhoL (zeroFactorCartanInclusion c H) = (C₀).rho H :=
  positiveFactor_rhoL Q C₀ (zeroFactorProductLieEquiv c) (zeroFactorCartanInclusion c)
    (zeroFactorCartanInclusion_square c) (zeroFactor_positive_inclusion μ hμ hc)
    (zeroFactor_positive_projection μ hμ hc) H

end ClassicalFPP.SectionFour
