import ClassicalFPP.StableComoduleRestriction
import ClassicalFPP.CompactNilradicalCohomologyMaps
import ClassicalFPP.ComoduleFactorization
import ClassicalFPP.FiniteRationalCochainCoefficients
import ClassicalFPP.CompactFiniteHom

noncomputable section

set_option quotPrecheck false

open CategoryTheory ClassicalFPP.Representations ClassicalFPP.RationalComodule
open Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ U : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup U] [Module ℂ U]
  [FiniteDimensional ℂ U] [TauCeti.Comodule ℂ B U]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "Res" => restrictCompactFunctor (Q.compactLiePairRestriction hC)
local notation "J" => Q.compactNilradicalComplexAtLevi hC hB
local notation "M" => Q.compactNilradicalCochainMap hC hB
local notation "G" => Q.compactNilradicalCohomologyMap hC hB
local notation "N" => Q.u.comap P.k.incl
local notation "W" => Q.compactNilradicalLeviModule hC hB

/-- A rational multiplicity map into compact nilradical cohomology
comes from a finite-dimensional original compact submodule of the
coefficient representation. -/
theorem exists_finite_compactNilradicalCohomology_lift
    (X : Representations.{u} (P.compactLiePair hC))
    (hred : IsLinearlyReductive.{u} B) (n : ℕ)
    (f : letI := (((J) ((Res).obj X)).cohomology n).coaction
      Hom ℂ B U (((J) ((Res).obj X)).cohomology n).V) :
    ∃ S : X.StableSubmodule, Module.Finite ℂ S.asGK.V ∧
      let i := ofMap S.inclusion S.inclusion_intertwines
      letI := (((J) ((Res).obj S.asGK)).cohomology n).coaction
      letI := (((J) ((Res).obj X)).cohomology n).coaction
      ∃ g : Hom ℂ B U (((J) ((Res).obj S.asGK)).cohomology n).V,
        (toComoduleHom (morphism_intertwines (G ((Res).map i) n))).comp g = f := by
  let Y := (Res).obj X
  let Z := ((J) Y).cycles n
  let B₀ := ((J) Y).boundariesInCycles n
  letI := ((J) Y).cohomology n |>.coaction
  letI := ((J) Y).term n |>.coaction
  letI := Z.asGK.coaction
  letI : TauCeti.Comodule ℂ B B₀.quotientGK.V := B₀.quotientGK.coaction
  let p := toComoduleHom B₀.projection_intertwines
  obtain ⟨z, hz⟩ := postcompose_surjective hred p B₀.carrier.toSubmodule.mkQ_surjective f
  let z₀ := (toComoduleHom Z.inclusion_intertwines).comp z
  letI : FiniteDimensional ℂ (W).V := inferInstanceAs (FiniteDimensional ℂ N)
  let T := Module.Dual ℂ (exteriorPowerModule hB (W) n).V
  let E := TensorProduct.comm ℂ X.V T
  let b := E.toLinearMap.comp z₀.toLinearMap
  letI := X.coaction
  obtain ⟨S₀, hS, hb⟩ := exists_finite_subcomodule_tensor_range X.coaction b
  let S := stableSubmoduleOfFullCompact (P.compactLiePair_full hC) S₀
  let i := ofMap S.inclusion S.inclusion_intertwines
  let Y' := (Res).obj S.asGK
  let i' := (Res).map i
  let Z' := ((J) Y').cycles n
  let B' := ((J) Y').boundariesInCycles n
  letI := ((J) Y').cohomology n |>.coaction
  letI := ((J) Y').term n |>.coaction
  letI := Z'.asGK.coaction
  letI : TauCeti.Comodule ℂ B B'.quotientGK.V := B'.quotientGK.coaction
  let a (k : ℕ) := M i' k
  have hai (k : ℕ) : Function.Injective (linearMap (a k)) := by
    apply Module.Flat.rTensor_preserves_injective_linearMap
    exact S₀.toSubmodule.subtype_injective
  let E' := TensorProduct.comm ℂ S.asGK.V T
  have hcomm : E.toLinearMap.comp (linearMap (a n)) =
      (S₀.toSubmodule.subtype.lTensor T).comp E'.toLinearMap := by
    apply TensorProduct.ext'
    intro u t
    change E ((S₀.toSubmodule.subtype u) ⊗ₜ[ℂ] t) =
      S₀.toSubmodule.subtype.lTensor T (E' (u ⊗ₜ[ℂ] t))
    rfl
  let j := toComoduleHom (morphism_intertwines (a n))
  have hrange (u : U) : z₀ u ∈ j.toLinearMap.range := by
    obtain ⟨v, hv⟩ := hb (LinearMap.mem_range_self b u)
    let v₀ : T ⊗[ℂ] S.asGK.V := v
    refine ⟨E'.symm v₀, E.injective ?_⟩
    have he := LinearMap.congr_fun hcomm (E'.symm v₀)
    exact he.trans ((congrArg (fun w : T ⊗[ℂ] S.asGK.V ↦
      S₀.toSubmodule.subtype.lTensor T w) (E'.apply_symm_apply v₀)).trans hv)
  obtain ⟨z₁, hz₁⟩ := exists_factor_through_injective j (hai n) z₀ hrange
  have hz₁c (u : U) : ((J) Y').d n (z₁ u) = 0 := by
    apply hai (n + 1)
    rw [← Q.compactNilradicalCochainMap_d hC hB, map_zero]
    have he : linearMap (a n) (z₁ u) = Z.inclusion (z u) := DFunLike.congr_fun hz₁ u
    rw [he]
    exact (z u).property
  let z' := Z'.codRestrictHom z₁ hz₁c
  refine ⟨S, hS, (toComoduleHom B'.projection_intertwines).comp z', ?_⟩
  apply Hom.ext
  intro u
  let w : Z'.asGK.V := z' u
  change linearMap (G i' n) (B'.projection w) = f u
  have he : linearMap (Cochain.mapCycles a (Q.compactNilradicalCochainMap_d hC hB i') n)
      w = z u := Subtype.ext (DFunLike.congr_fun hz₁ u)
  exact (Cochain.mapCohomology_projection a (Q.compactNilradicalCochainMap_d hC hB i') n w).trans
    ((congrArg B₀.projection he).trans (DFunLike.congr_fun hz u))

end ClassicalFPP.ProperThetaStableParabolic
