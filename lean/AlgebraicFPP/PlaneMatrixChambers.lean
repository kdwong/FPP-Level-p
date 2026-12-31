import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSplitMatrices
import AlgebraicFPP.PlaneSplitProjection
import AlgebraicFPP.PlaneFlags

/-! Simultaneous continuous parameters at every ordering of the signed planes. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
open SectionSeven SectionSeven.SignedOrder
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
namespace SplitMatrices
variable (F : SplitMatrices P r J) (a : Grade r)

local notation "G" => ℂ ⊗[ℝ] g
local notation "κ" => killingForm ℂ (G)
local notation "B" => rationalStabilizerCoordinate P.adjoint (F.H a.val)
local notation "u" => rationalStabilizerRestriction P.adjoint (F.H a.val)
local notation "W" => SRV.elementCentralizer (F.H a.val)

def axis (i : Fin r) := F.H (Pi.single i 1)

theorem axis_mem (i : Fin r) : F.axis i ∈ (W) := by
  change ⁅F.H a.val,F.axis i⁆ = 0
  rw [← lie_skew]
  exact (congrArg Neg.neg (show ⁅F.axis i,F.H a.val⁆ = 0 from
    F.centralizer a (Pi.single i 1) (show F.H a.val ∈ (W) from lie_self _))).trans neg_zero

theorem axis_central (i : Fin r) (X : G) (hx : X ∈ (W)) : ⁅F.axis i,X⁆ = 0 :=
  F.centralizer a (Pi.single i 1) hx

theorem axis_anti (i : Fin r) : F.axis i ∈ P.p :=
  (cartan_noncompact_iff_complexTheta_neg _).mpr (F.split _)

variable (hs : ∀ i, F.axis i ≠ 0)
    (ho : ∀ i j, i ≠ j → killingForm ℂ (ℂ ⊗[ℝ] g) (F.axis i) (F.axis j) = 0)

include hs in
theorem length_ne (i : Fin r) : κ (F.axis i) (F.axis i) ≠ 0 := by
  have h := P.cartanHermitianForm_positive (F.axis i) (hs i)
  rw [P.cartanHermitianForm_eq,show complexificationConjugation g (F.axis i) = F.axis i from
    F.real _,P.complexificationTheta_neg (F.axis_anti i), map_neg,neg_neg] at h
  exact fun e ↦ by rw [e,Complex.zero_re] at h; exact (lt_irrefl _ h)

def dualAxes : IsFlag.DualAxes P (u) (W) (Fin r) where
  axis i := ⟨F.axis i,F.axis_mem a i⟩
  dual i := (κ (F.axis i) (F.axis i))⁻¹ • F.axis i
  noncompact i := P.p.smul_mem _ (F.axis_anti i)
  fixed i := by
    rw [map_smul,show (compactPair P (u)).adjoint.coact (F.axis i) =
      F.axis i ⊗ₜ[ℂ] (1:B) from F.fixes a (Pi.single i 1),TensorProduct.smul_tmul']
  central i Z hZ :=
    (LinearMap.congr_fun (map_smul (LieAlgebra.ad ℂ (G)) _ (F.axis i)) Z).trans
    ((congrArg (fun z : G ↦ (κ (F.axis i) (F.axis i))⁻¹ • z) (F.axis_central a i Z hZ)).trans (smul_zero _))
  pairing i j := by
    change κ (_ • F.axis i) (F.axis j) = _
    rw [map_smul,LinearMap.smul_apply,smul_eq_mul]
    split
    · subst j
      exact inv_mul_cancel₀ (F.length_ne hs i)
    · rename_i e
      rw [ho i j e,mul_zero]

variable [P.pairCoordinates.Presentation] (K : ABPTV.CompactRealization A)
  (hp : P.AdjointDefinedOverReal) [(splitLevi P (F.H a.val)).Presentation]

include hs ho K hp in
theorem chambers :
    ∃ D : PlaneFlags P (splitLevi P (F.H a.val)) (Fin r → ℂ) r,
      (∀ b, IsFlag P (u) (F.H b.val) (D.flag b)) ∧
      ∀ b x, (D.split b).projection x = (F.dualAxes a hs ho).coordinates x.val := by
  choose N hN using F.flag K hp a
  exact ⟨⟨N,fun b ↦ (hN b).splitData (F.dualAxes a hs ho),
    fun b c ↦ (hN b).compact.trans (hN c).compact.symm,
    fun b ↦ (hN b).meets⟩,hN,fun _ _ ↦ rfl⟩

#print axioms chambers
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
