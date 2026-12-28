import ClassicalFPP.SequentialProjectiveDimension
import ClassicalFPP.RelativePairCoefficients
import ClassicalFPP.LieInductionShapiro
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.LinearAlgebra.ExteriorPower.Basis

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP

universe u v

section Adjunction

variable {C D : Type u} [Category.{v} C] [Category.{v} D] [Abelian C] [Abelian D]
  [Linear ℂ C] [Linear ℂ D] [HasExt.{v} C] [HasExt.{v} D] [EnoughInjectives D]
  {F : C ⥤ D} {G : D ⥤ C} (a : F ⊣ G) [G.Additive]
  [G.PreservesHomology] [G.PreservesInjectiveObjects]

include a in
/-- The projective dimension bound on the actual induced source gives
vanishing of the Hom cohomology with coefficients in the right adjoint. -/
theorem injectiveExtCochains_rightAdjoint_isZero_above
    (X : C) (Y : D) (d n : ℕ) (hn : d < n) (hX : HasProjectiveDimensionLE (F.obj X) d) :
    IsZero ((injectiveExtCochains (R := ℂ)
      (RightDerived.mapInjectiveResolution G (InjectiveResolution.of Y)) X).homology n) := by
  cases n with
  | zero => omega
  | succ n =>
    let I := InjectiveResolution.of Y
    let J := RightDerived.mapInjectiveResolution G I
    apply (injectiveHomology_isZero_iff_primitives J X n).mpr
    intro f hf
    letI : F.Additive := a.left_adjoint_additive
    let e (k : ℕ) := a.homAddEquiv X (I.cocomplex.X k)
    let f₀ := (e (n + 1)).symm f
    have hf₀ : f₀ ≫ I.cocomplex.d (n + 1) (n + 2) = 0 := by
      apply (e (n + 2)).injective
      rw [map_zero]
      change a.homEquiv X _ (f₀ ≫ I.cocomplex.d (n + 1) (n + 2)) = 0
      rw [a.homEquiv_naturality_right]
      have he : a.homEquiv X (I.cocomplex.X (n + 1)) f₀ = f :=
        (e (n + 1)).apply_symm_apply f
      rw [he]
      exact hf
    obtain ⟨b, hb⟩ := exists_injective_primitive_of_projectiveDimension I d n hn hX f₀ hf₀
    refine ⟨e n b, ?_⟩
    change a.homEquiv X _ b ≫ G.map (I.cocomplex.d n (n + 1)) = f
    rw [← a.homEquiv_naturality_right, hb]
    exact (e (n + 1)).apply_symm_apply f

end Adjunction

namespace LieCochain

attribute [local instance 100] LieRing.ofAssociativeRing

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [FiniteDimensional ℂ g]
  (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [P.Presentation] (Q : GKCoordinates B H) [Q.Presentation]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact = P.adjoint.coact.comp H.incl.toLinearMap)
  (hB : AlgebraicPointsSeparate B) (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : ∀ D x, LinearMap.tensorComponent (tangentFunctional B D) (P.adjoint.coact x) =
    ⁅P.inclusion D, x⁆)
  (hQ : Function.Surjective Q.inclusion) (hred : IsLinearlyReductive.{u} B)

/-- The standard resolution of a finite pair coefficient stops in the
dimension of the quotient by the compact tangent Lie algebra. -/
theorem relativePairProjectiveResolutionTensor_isZero_above
    (T : Representations.{u} P) [FiniteDimensional ℂ T.V]
    (n : ℕ) (hn : Module.finrank ℂ (g ⧸ H.toSubmodule) < n) :
    IsZero ((relativePairProjectiveResolutionTensor H P Q hP hi hB hinc hder hQ hred T).complex.X n) := by
  let W := relativeExteriorGKModule H P Q hP hi hB hinc hder n
  letI : Subsingleton W.V :=
    (Module.finrank_eq_zero_iff_of_free ℂ (⋀[ℂ]^n (g ⧸ H.toSubmodule))).mp (by
      rw [exteriorPower.finrank_eq, Nat.choose_eq_zero_of_lt hn])
  have hW : IsZero W := (IsZero.iff_id_eq_zero _).mpr
    (hom_ext (LinearMap.ext fun x ↦ Subsingleton.elim _ _))
  let Ind := RationalInduction.lieInductionFunctor H P Q hP hi hinc hder
  letI := RationalInduction.lieInductionFunctor_additive H P Q hP hi hinc hder
  exact (tensorRight T hB).map_isZero (Ind.map_isZero hW)

include Q hP hi hB hinc hder hQ hred in
/-- An exact projective-preserving induction functor carries this
dimension bound to the induced coefficient. -/
theorem hasProjectiveDimensionLE_of_relativeInduction
    {D : Type v} [Category.{u} D] [Abelian D] [Linear ℂ D] [HasExt.{u} D]
    (F : Representations.{u} P ⥤ D) [F.Additive] [F.PreservesHomology]
    [F.PreservesProjectiveObjects] (T : Representations.{u} P) [FiniteDimensional ℂ T.V] :
    HasProjectiveDimensionLE (F.obj T) (Module.finrank ℂ (g ⧸ H.toSubmodule)) := by
  let J := relativePairProjectiveResolutionTensor H P Q hP hi hB hinc hder hQ hred T
  exact hasProjectiveDimensionLE_of_resolution (F.mapProjectiveResolution J) _
    (fun n hn ↦ F.map_isZero
      (relativePairProjectiveResolutionTensor_isZero_above H P Q hP hi hB hinc hder hQ hred T n hn))

end LieCochain

end ClassicalFPP
