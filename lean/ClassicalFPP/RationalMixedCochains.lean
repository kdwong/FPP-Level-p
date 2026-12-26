import ClassicalFPP.MixedQuotientLieCochain
import ClassicalFPP.RationalHomCovariance
import ClassicalFPP.ExteriorTangent

noncomputable section

open ClassicalFPP.RationalComodule WithConv
open scoped TensorProduct

namespace ClassicalFPP.LieCochain

attribute [local instance 100] LieRing.ofAssociativeRing

variable {B W N V : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing W] [LieAlgebra ℂ W] [FiniteDimensional ℂ W] [LieRing N] [LieAlgebra ℂ N]
  [AddCommGroup V] [Module ℂ V]
  (L : LieSubalgebra ℂ W) (t : N →ₗ⁅ℂ⁆ L)
  (dW : TauCeti.Comodule ℂ B W) (dN : TauCeti.Comodule ℂ B N)
  (dT : TauCeti.Comodule ℂ B (W ⧸ L.toSubmodule))
  (hq : (L.toSubmodule.mkQ.rTensor B).comp dW.coact = dT.coact.comp L.toSubmodule.mkQ)
  (hi : ((L.incl.comp t).toLinearMap.rTensor B).comp dN.coact =
    dW.coact.comp (L.incl.comp t).toLinearMap)
  (hbr : ∀ (p : B →ₐ[ℂ] ℂ) (x y : W),
    atPoint p dW ⁅x, y⁆ = ⁅atPoint p dW x, atPoint p dW y⁆)

local notation "T" => W ⧸ L.toSubmodule
local notation "i" => L.incl.comp t

include hq hi hbr in
/-- The quotient adjoint action is covariant under compatible rational coactions. -/
theorem quotientAdjoint_atPoint_covariant (p : B →ₐ[ℂ] ℂ) (x : N) (v : T) :
    atPoint p dT (quotientAdjointLieHom L (t x) v) =
      quotientAdjointLieHom L (t (atPoint p dN x)) (atPoint p dT v) := by
  obtain ⟨y, rfl⟩ := L.toSubmodule.mkQ_surjective v
  change atPoint p dT (L.toSubmodule.mkQ ⁅(i) x, y⁆) = _
  rw [atPoint_natural p L.toSubmodule.mkQ hq, atPoint_natural p L.toSubmodule.mkQ hq]
  change L.toSubmodule.mkQ (atPoint p dW ⁅(i) x, y⁆) =
    L.toSubmodule.mkQ ⁅(i) (atPoint p dN x), atPoint p dW y⁆
  have hx : atPoint p dW ((i) x) = (i) (atPoint p dN x) :=
    atPoint_natural p (i).toLinearMap hi x
  rw [hbr, hx]

variable (c : TauCeti.Comodule ℂ B V) (hB : AlgebraicPointsSeparate B)
  (ρ : W →ₗ⁅ℂ⁆ Module.End ℂ V)
  (hρ : ∀ (p : B →ₐ[ℂ] ℂ) (x : W) (v : V),
    atPoint p c (ρ x v) = ρ (atPoint p dW x) (atPoint p c v))

local instance mixedCochainExteriorFinite (r : ℕ) : FiniteDimensional ℂ (⋀[ℂ]^r T) :=
  Module.Finite.of_basis ((Module.finBasis ℂ T).exteriorPower r)

include hq hi hbr hρ in
set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual mixed exterior Hom coefficient has a covariant rational compact action. -/
theorem mixedQuotientCochainAction_atPoint_covariant
    (r : ℕ) (p : WithConv (B →ₐ[ℂ] ℂ)) (x : N) (f : (⋀[ℂ]^r T) →ₗ[ℂ] V) :
    atPoint p.ofConv (homComodule (exteriorPowerComodule dT r) c hB)
        (mixedQuotientCochainAction L t ρ r x f) =
      mixedQuotientCochainAction L t ρ r (atPoint p.ofConv dN x)
        (atPoint p.ofConv (homComodule (exteriorPowerComodule dT r) c hB) f) := by
  let τ := (relativeExteriorAction L r).comp t
  have hτ (p : WithConv (B →ₐ[ℂ] ℂ)) (x : N) (w : ⋀[ℂ]^r T) :
      atPoint p.ofConv (exteriorPowerComodule dT r) (τ x w) =
        τ (atPoint p.ofConv dN x) (atPoint p.ofConv (exteriorPowerComodule dT r) w) := by
    simp only [exteriorPower_atPoint]
    exact exteriorAction_natural (atPoint p.ofConv dT) (quotientAdjointLieHom L (t x))
      (quotientAdjointLieHom L (t (atPoint p.ofConv dN x)))
      (quotientAdjoint_atPoint_covariant L t dW dN dT hq hi hbr p.ofConv x) r w
  have hρN (p : WithConv (B →ₐ[ℂ] ℂ)) (x : N) (v : V) :
      atPoint p.ofConv c (ρ ((i) x) v) = ρ ((i) (atPoint p.ofConv dN x)) (atPoint p.ofConv c v) := by
    have hx : atPoint p.ofConv dW ((i) x) = (i) (atPoint p.ofConv dN x) :=
      atPoint_natural p.ofConv (i).toLinearMap hi x
    rw [hρ, hx]
  exact homComodule_action_covariant dN (exteriorPowerComodule dT r) c hB
    (ρ.comp (i)).toLinearMap τ.toLinearMap (mixedQuotientCochainAction L t ρ r).toLinearMap
    (fun _ _ _ ↦ rfl) hρN hτ p x f

end ClassicalFPP.LieCochain
