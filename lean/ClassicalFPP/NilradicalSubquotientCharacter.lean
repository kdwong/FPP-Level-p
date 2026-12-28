import ClassicalFPP.NilradicalLeviCohomologyCharacter
import ClassicalFPP.SectionThreeRealization

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "lift" => UniversalEnvelopingAlgebra.lift ℂ
local notation "Z" => Subalgebra.center ℂ

/-- The projected ambient centre acts by the ambient infinitesimal
character on every subquotient of nilradical cohomology. -/
theorem nilradicalSubquotient_projectedCentral_smul
    (hB : RationalComodule.AlgebraicPointsSeparate B) (M : Representations.{u} P.pairCoordinates)
    (χ : Z (U 𝔤) →ₐ[ℂ] ℂ) (hχ : HasInfinitesimalCharacter M.action χ)
    (n : ℕ) (Y : Representations.{u} Q.leviPair)
    (hsub : Representations.IsSubquotient Y (Q.nilradicalCohomology hB M n))
    (z : Z (U 𝔤)) (v : Y.V) :
    lift Y.action (Q.invariantCentralProjection z).val v = χ z • v := by
  let a := Q.invariantCentralProjection z
  have hmap {V W : Representations.{u} Q.leviPair} (f : V ⟶ W) (w : V.V) :
      Representations.linearMap f (lift V.action a.val w) =
        lift W.action a.val (Representations.linearMap f w) := by
    let _ := V.envelopingModule
    let _ := W.envelopingModule
    exact (Representations.envelopingLinearMap (Representations.morphism_intertwines f)).map_smul a.val w
  obtain ⟨S, i, q, hi, hq⟩ := hsub
  have hS (s : S.V) : lift S.action a.val s = χ z • s := by
    apply hi
    rw [hmap, map_smul]
    exact Q.nilradicalCohomology_projectedCentral_smul hB M z (χ z) (hχ z) n (Representations.linearMap i s)
  obtain ⟨s, rfl⟩ := hq v
  change lift Y.action a.val (Representations.linearMap q s) = χ z • Representations.linearMap q s
  rw [← hmap, hS, map_smul]

/-- If the subquotient has an infinitesimal character, its pullback along
the parabolic projection agrees with the ambient infinitesimal character. -/
theorem nilradicalSubquotient_character_projected
    (hB : RationalComodule.AlgebraicPointsSeparate B) (M : Representations.{u} P.pairCoordinates)
    (χ : Z (U 𝔤) →ₐ[ℂ] ℂ) (hχ : HasInfinitesimalCharacter M.action χ)
    (n : ℕ) (Y : Representations.{u} Q.leviPair) (hY : Nontrivial Y.V)
    (hsub : Representations.IsSubquotient Y (Q.nilradicalCohomology hB M n))
    (ψ : Z (U Q.l) →ₐ[ℂ] ℂ) (hψ : HasInfinitesimalCharacter Y.action ψ)
    (z : Z (U 𝔤)) :
    ψ (Q.invariantCentralProjection z) = χ z := by
  let _ := hY
  obtain ⟨v, hv⟩ := exists_ne (0 : Y.V)
  apply smul_left_injective ℂ hv
  exact (hψ _ v).symm.trans
    (Q.nilradicalSubquotient_projectedCentral_smul hB M χ hχ n Y hsub z v)

end ClassicalFPP.ProperThetaStableParabolic
