import ClassicalFPP.FixedEnvelopingLieRestriction
import ClassicalFPP.InvariantEnvelopingProjection
import ClassicalFPP.ExternalBottomLayer

noncomputable section

open CategoryTheory TauCeti.Comodule ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.GKModule

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A g : Type u} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : PairCoordinates A g} {T : Type v} [AddCommGroup T] [Module ℂ T]
  (c : TauCeti.Comodule ℂ A T) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hA : AlgebraicPointsSeparate A)

local notation "K" => fixedEnvelopingSubalgebra P.adjoint hP
local notation:max "ρ" X:arg => UniversalEnvelopingAlgebra.lift ℂ (GKModule.action X)

set_option maxHeartbeats 800000 in
include hA in
/-- A fixed enveloping element acts on the compact multiplicity space by
postcomposition with its action on the target. -/
def fixedEnveloping_compactHomEnd (X : GKModule.{u} P) (a : K) :
    letI := c
    letI := X.coaction
    Module.End ℂ (Hom ℂ A T X.V) := by
  letI := c
  letI := X.coaction
  let p : Hom ℂ A X.V X.V :=
    ⟨(ρ X) a.val, (fixedEnveloping_action_colinear hP hA a.val a.property X).symm⟩
  exact
    { toFun := fun f ↦ p.comp f
      map_add' := fun f k ↦ Hom.ext fun t ↦ ((ρ X) a.val).map_add (f t) (k t)
      map_smul' := fun z f ↦ Hom.ext fun t ↦ ((ρ X) a.val).map_smul z (f t) }

variable [FiniteDimensional ℂ T] [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A)]

/-- A nonzero equivariant linear map between the multiplicity spaces of
one compact type identifies the two irreducible ambient modules. -/
theorem nonempty_iso_of_invariantMultiplicityMap
    {X Y : GKModule.{u} P} (E : FiniteCoalgebraDecomposition A)
    (hconn : ∀ e : A, e * e = e → e = 0 ∨ e = 1)
    (hX : X.IsIrreducible) (hY : Y.IsIrreducible)
    (q : letI := c; letI := X.coaction; letI := Y.coaction;
      Hom ℂ A T X.V →ₗ[ℂ] Hom ℂ A T Y.V)
    (hq : ∃ f, q f ≠ 0)
    (h : ∀ (a : K) f, q (fixedEnveloping_compactHomEnd c hP hA X a f) =
      fixedEnveloping_compactHomEnd c hP hA Y a (q f)) : Nonempty (X ≅ Y) := by
  letI := c
  letI := X.coaction
  letI := Y.coaction
  obtain ⟨f, hf⟩ := hq
  by_contra hn
  obtain ⟨a, ha, h₁, h₂⟩ := X.exists_fixed_enveloping_distinguishing_pair_modules
    c hP E hA hconn hX hY hn f (q f)
  let b : K := ⟨a, ha⟩
  have he₁ : fixedEnveloping_compactHomEnd c hP hA X b f = f := Hom.ext h₁
  have he₂ : fixedEnveloping_compactHomEnd c hP hA Y b (q f) = 0 := Hom.ext h₂
  exact hf (by simpa only [he₁, he₂] using h b f)

end ClassicalFPP.GKModule

namespace ClassicalFPP.BottomLayerSubquotient

open GKModule

universe u

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B}
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)
  (X : HarishChandraAction P V) (Z : GKModule.{u} Q.leviPair)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "K" => fixedEnvelopingSubalgebra P.adjoint P.preservesBracket

/-- An equivariant comparison of the prescribed compact multiplicity
spaces identifies the realized quotient with the specified ambient module. -/
theorem nonempty_of_invariantMultiplicityMap
    (E : FiniteCoalgebraDecomposition A) (δ : CompactType A₀)
    (Y : GKModule.{u} P.pairCoordinates) (hY : Y.IsIrreducible) (hX : X.IsIrreducible)
    (hsub : GKModule.IsSubquotient Y (Q.rightCohomologicalInduction Q.degree Z))
    (q : letI := δ.action; letI := X.compactAction; letI := Y.coaction
      Hom ℂ A (Fin δ.dim → ℂ) V →ₗ[ℂ] Hom ℂ A (Fin δ.dim → ℂ) Y.V)
    (hq : ∃ f, q f ≠ 0)
    (h : ∀ (a : K) f,
      q (fixedEnveloping_compactHomEnd δ.action P.preservesBracket C.ambientPoints X.toGKModule a f) =
        fixedEnveloping_compactHomEnd δ.action P.preservesBracket C.ambientPoints Y a (q f)) :
    Nonempty (BottomLayerSubquotient Q Z X) := by
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A) :=
    Module.Finite.of_injective P.inclusion.toLinearMap P.injective_inclusion
  obtain ⟨e⟩ := nonempty_iso_of_invariantMultiplicityMap (X := X.toGKModule) (Y := Y)
    δ.action P.preservesBracket
    C.ambientPoints E C.ambientConnected hX hY q hq h
  obtain ⟨N, i, p, hi, hp⟩ := hsub
  exact ⟨⟨N, i, p ≫ e.inv, hi, (surjective_of_epi e.inv).comp hp⟩⟩

end ClassicalFPP.BottomLayerSubquotient
