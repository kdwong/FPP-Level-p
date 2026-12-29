import LanglandsLean.RepresentationTheory.HarishChandra.InfinitesimalCharacters.HarishChandraCenter
import ClassicalFPP.AdmissibleSchur
import ClassicalFPP.CartanPairConnectedIntertwiners
import AlgebraicFPP.HCForms
import AlgebraicFPP.HCAdmissibleSchur

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.ABPTV

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀]
  [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [AddCommGroup V] [Module ℂ V] {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation] (X : Langlands.HarishChandra.HC.{u} ρX.pair)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "U" => UniversalEnvelopingAlgebra ℂ 𝔤
local notation "Z" => Subalgebra.center ℂ U

/-- An irreducible Harish–Chandra module for a connected compact group
has an infinitesimal character. -/
theorem exists_infinitesimalCharacter_of_connected (hX : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible)
    (hA : RationalComodule.AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hconn : ∀ e : ℂ ⊗[ℝ] A₀, e * e = e → e = 0 ∨ e = 1) :
    ∃ χ : Z →ₐ[ℂ] ℂ, HasInfinitesimalCharacter X.obj.lieAction χ := by
  let Y := inCoordinates (P := P.pairCoordinates) ρX X
  let := Y.coaction
  have := (Representations.simple_iff Y).mp hX
  apply (Y.isHC_iff.mp X.property).exists_infinitesimalCharacter
  intro z
  let d := UniversalEnvelopingAlgebra.lift ℂ Y.action
  let f := d z.val
  have hc := P.colinear_of_compactTangentIntertwining hA hconn f (fun D v ↦ by
    have hD (w : Y.V) : Y.action (P.inclusion D) w =
        RationalComodule.lieAction Y.V D w := LinearMap.congr_fun (Y.differential D) w
    rw [← hD v, ← hD (f v)]
    have h := congrArg d ((Subalgebra.mem_center_iff.mp z.property)
      (UniversalEnvelopingAlgebra.ι ℂ (P.inclusion D))).symm
    simpa only [f, d, map_mul, UniversalEnvelopingAlgebra.lift_ι_apply, Module.End.mul_apply]
      using DFunLike.congr_fun h v)
  exact (Representations.colinear_iff Y Y f).mp hc

end ClassicalFPP.ABPTV
