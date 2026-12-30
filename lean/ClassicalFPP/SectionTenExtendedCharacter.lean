import ClassicalFPP.SectionTenExtendedRange
import ClassicalFPP.SectionTenExtendedDegree
import ClassicalFPP.SectionTenLeviCharacter

/-! Levi infinitesimal character for the extended grading. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionTen
open ProductSystem

variable {A B U g h n : Type} [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [CommRing U] [HopfAlgebra ℝ U]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [IsSemisimple ℝ h]
  [LieRing n] [LieAlgebra ℝ n] [FiniteDimensional ℝ n] [IsSemisimple ℝ n]
  {R : CartanPair U n} [R.pairCoordinates.Presentation] {P : CartanPair A g} [P.pairCoordinates.Presentation] {S : CartanPair B h} [S.pairCoordinates.Presentation]

local notation "L" => ℂ ⊗[ℝ] g
local notation "M" => ℂ ⊗[ℝ] h
local notation "N" => ℂ ⊗[ℝ] n


namespace RealFactors
variable [IsKilling ℂ (ℂ ⊗[ℝ] g)] [IsKilling ℂ (ℂ ⊗[ℝ] h)]
  [IsKilling ℂ (ℂ ⊗[ℝ] n)] {I : Type} [CommRing I] [HopfAlgebra ℂ I]
  (F : RealFactors R P S) (Q : ProperThetaStableParabolic P I) [Q.ambientPair.Presentation]
  (D : PositiveCartan (ℂ ⊗[ℝ] h))

local notation "T" => cartan F.e Q.C D
local notation "C₀" => positive F.e Q.C D
local notation "z₀" => grading F.e Q.C D Q.grading 0


variable {J : Type} [CommRing J] [HopfAlgebra ℂ J]
  (f : (ℂ ⊗[ℝ] U) →ₐc[ℂ] J) (hs : Function.Surjective f)
  (hf : RingHom.ker f.toAlgHom.toRingHom =
    rationalStabilizerIdeal R.adjoint.coact (grading F.e Q.C D Q.grading 0).val)

local notation "Q₀" => F.extend Q D f hs hf
local notation "W₀" => join F.e Q.C D

/-- Tensoring the inducing representation with the full second factor
preserves the normalized parameter of the first factor. The shift on
the second factor is the half-sum of all its positive roots. -/
theorem extend_character [(F.extend Q D f hs hf).ambientPair.Presentation]
    (X : Representations.{0} Q.leviPair) (Y : Representations.{0} S.pairCoordinates)
    (Z : Representations.{0} (Q₀).leviPair)
    (j : X.V ⊗[ℂ] Y.V →ₗ[ℂ] Z.V) (hsur : Function.Surjective j)
    (hj : ∀ x y v w, j (X.action x v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] Y.action y w) =
      Z.action ((F.factors Q D f hs hf).leviEquiv.symm (x,y)) (j (v ⊗ₜ[ℂ] w)))
    (μ : Module.Dual ℂ Q.C.h) (ν : Module.Dual ℂ D.h)
    (hμ : Q.HasLeviInfinitesimalCharacter X μ)
    (hν : HasInfinitesimalCharacter Y.action (D.centralCharacter ν)) :
    (Q₀).HasLeviInfinitesimalCharacter Z ((W₀) (μ,ν)) := by
  let r : Module.Dual ℂ (T) := (Q₀).rhoL
  have hr : r = (W₀) (Q.rhoL,D.rho) := F.extend_rhoL Q D f hs hf
  have hh : (W₀) (μ + Q.rhoL,ν + D.rho) = (W₀) (μ,ν) + r := by
    rw [hr,← map_add]
    rfl
  have hχ := levi_character F.e Q.C D Q.l (Q₀).l Q.cartan_le_levi (Q₀).cartan_le_levi
    (F.levi_mem Q D) X.action Y.action Z.action j hsur hj (μ + Q.rhoL) ν hμ hν
  rw [hh] at hχ
  exact hχ

end RealFactors
end ClassicalFPP.SectionTen
