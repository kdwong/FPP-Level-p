import AlgebraicFPP.LeviAdjointCharacter
import AlgebraicFPP.RealShiftCharacter

/-! For a Hermitian inducing module the ambient parameters of
all determinant powers are fixed by the Cartan involution modulo
the Weyl group. No irreducibility is needed for the deformed modules. -/

noncomputable section
open Module LieAlgebra LieModule Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
open scoped TensorProduct ComplexConjugate Classical
set_option autoImplicit false
set_option maxRecDepth 3100
set_option maxHeartbeats 410000
set_option quotPrecheck false

namespace ClassicalFPP.ProperThetaStableParabolic
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g V : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [AddCommGroup V] [Module ℂ V]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A g} [P.pairCoordinates.Presentation]
  (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "j" => TauCeti.UniversalEnvelopingAlgebra.map ℂ Q.l.incl
local notation "adj" => complexEnvelopingAdjoint g
local notation "ι₀" => UniversalEnvelopingAlgebra.ι ℂ


variable {D : CompactWeightData P} (C : BottomLayerCartan D Q)
  (Z : Representations.{0} Q.leviPair) (lam : Dual ℂ Q.C.h)
  (hZ : Q.HasLeviInfinitesimalCharacter Z lam)
  (H : Z.InvariantHermitianForm (Q.leviPairConjugation C.realAdjoint))
  (hH : H.toForm.Nondegenerate) [Nontrivial Z.V]

include hZ hH in
theorem determinantPower_adjoint (n : ℕ) (z : Subalgebra.center ℂ (U 𝔤)) :
    let x := lam + Q.rhoU + (2 * (n : ℂ)) • Q.rhoU
    Q.C.centralCharacter x (centralAdjoint z) = conj (Q.C.centralCharacter x z) := by
  let W := Q.determinantPowerLevi Z (n+1)
  let F := Q.determinantPowerLeviInvariantHermitianForm C.realAdjoint Z (n+1) H
  let : Nontrivial W.V := (inferInstance : Nontrivial Z.V)
  have hF : F.toForm.Nondegenerate := hH
  have hi : ∀ x : Q.l, ∀ v w, F.toForm (W.action x v) w =
      F.toForm v (-W.action (Q.leviConjugation x) w) := F.lieInvariant
  obtain ⟨χ,hχ,he⟩ := Q.exists_leviRhoTwist_centralCharacter Z lam hZ (2 * ((n+1 : ℕ) : ℂ))
  have ht := ParabolicPBW.projected_adjoint_character Q W.action F.toForm hi hF χ hχ z
  have hw : lam + Q.rhoU + (2 * (n : ℂ)) • Q.rhoU =
      lam + (2 * ((n+1 : ℕ) : ℂ) - 1) • Q.rhoU := by
    rw [Nat.cast_add,Nat.cast_one,show 2 * ((n : ℂ) + 1) - 1 = 1 + 2 * (n : ℂ) by ring,
      add_smul,one_smul,add_assoc]
  dsimp only
  rw [hw,← he]
  exact ht

include hZ hH in
theorem determinantPower_theta (hC : P.StableCartan Q.C) (Λ : Q.C.DominantRealParameter)
    (he : Q.C.centralCharacter (lam + Q.rhoU) = Λ.centralCharacter) (n : ℕ) :
    let x := lam + Q.rhoU + (2 * (n : ℂ)) • Q.rhoU
    Q.C.centralCharacter (x.comp C.thetaCartan) = Q.C.centralCharacter x := by
  refine Q.theta_of_adjoint C hC _ ?_ (Q.determinantPower_adjoint C Z lam hZ H hH n)
  simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_natCast] using
    Q.shifted_weight_real (lam + Q.rhoU) Λ he (2 * (n : ℝ))

end ClassicalFPP.ProperThetaStableParabolic
