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
  let Y := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X)
  let d := UniversalEnvelopingAlgebra.lift ℂ Y.action
  let _ := Y.coaction
  let _ : Nontrivial X.obj.V := hX.1
  have hscalar (z : Z) : ∃ a : ℂ, d z.val = a • LinearMap.id := by
    let f := d z.val
    have hf (x : 𝔤) (v : X.obj.V) : f (Y.action x v) = Y.action x (f v) := by
      have h := congrArg d (Subalgebra.mem_center_iff.mp z.property
        (UniversalEnvelopingAlgebra.ι ℂ x))
      rw [map_mul, map_mul] at h
      change d (UniversalEnvelopingAlgebra.ι ℂ x) * f =
        f * d (UniversalEnvelopingAlgebra.ι ℂ x) at h
      simp only [d, UniversalEnvelopingAlgebra.lift_ι_apply] at h
      exact (congrArg (fun F : Module.End ℂ X.obj.V ↦ F v) h).symm
    have hc := P.colinear_of_compactTangentIntertwining hA hconn f (fun D v ↦ by
      have hD (w : Y.V) : Y.action (P.inclusion D) w =
          RationalComodule.lieAction Y.V D w := LinearMap.congr_fun (Y.differential D) w
      rw [← hD v, ← hD (f v)]
      exact hf (P.inclusion D) v)
    exact ABPTV.endomorphism_scalar X hX hA (Representations.ofMap f ⟨hf, hc.symm⟩)
  let D : Z →ₐ[ℂ] Module.End ℂ X.obj.V := d.comp (Subalgebra.center ℂ U).val
  let s := Algebra.ofId ℂ (Module.End ℂ X.obj.V)
  let e := AlgEquiv.ofInjectiveField s
  let F := D.codRestrict s.range (fun z ↦ by
    obtain ⟨c, hc⟩ := hscalar z
    exact ⟨c, hc.symm⟩)
  refine ⟨e.symm.toAlgHom.comp F, fun z v ↦ ?_⟩
  exact (congrArg (fun T : s.range ↦ T.val v) (e.apply_symm_apply (F z))).symm

end ClassicalFPP.ABPTV
