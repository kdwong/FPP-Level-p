import SharedGK.CharacterAdjunction
import ClassicalFPP.ZuckermanDerived
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

noncomputable section

set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits ClassicalFPP.GKModule
open scoped TensorProduct

namespace ClassicalFPP

universe u

variable {A B g : Type u} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : PairCoordinates A g} {Q : PairCoordinates B g}

local notation "Tw" => characterTwistFunctor

variable (r : PairCoordinates.CompactRestriction P Q)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (χ : PairCharacter P) (ψ : PairCharacter Q)
  (hχ : PairCharactersCompatible χ ψ LieHom.id r.coordinate.toAlgHom)

local notation "c" => r.coordinate.toCoalgHom.toLinearMap
local notation "Γ" => zuckermanFunctor (Q := Q) hP c

include hχ in
/-- Compatible character twists commute with the actual Zuckerman
functor, through the comparison preserving the evaluation maps. -/
def zuckermanCharacterTwistIso : (Γ) ⋙ Tw χ ≅ Tw ψ ⋙ (Γ) := by
  let h (Y : GKModule.{u} Q) := Y.isZuckerman_zuckermanModule hP c
  let h₀ (Y : GKModule.{u} Q) :=
    pairCharacterTwist_zuckerman χ ψ r.coordinate.toAlgHom hχ Y ((Γ).obj Y) (Y.zuckermanCounit hP c) (h Y)
  let h₁ (Y : GKModule.{u} Q) := (pairCharacterTwist ψ Y).isZuckerman_zuckermanModule hP c
  refine NatIso.ofComponents (fun Y ↦ (h₀ Y).iso (h₁ Y)) ?_
  intro Y Z f
  apply (h₁ Z).hom_ext
  apply LinearMap.ext
  intro v
  let iY := linearMap ((h₀ Y).iso (h₁ Y)).hom
  let iZ := linearMap ((h₀ Z).iso (h₁ Z)).hom
  let f₀ := linearMap ((Γ).map f)
  let f₁ := linearMap ((Γ).map ((Tw ψ).map f))
  let eY := Y.zuckermanCounit hP c
  let eZ := Z.zuckermanCounit hP c
  let eY' := (pairCharacterTwist ψ Y).zuckermanCounit hP c
  let eZ' := (pairCharacterTwist ψ Z).zuckermanCounit hP c
  have hZ : eZ' (iZ (f₀ v)) = eZ (f₀ v) :=
    LinearMap.congr_fun ((h₀ Z).counit_iso_hom (h₁ Z)) (f₀ v)
  have hY : eY' (iY v) = eY v :=
    LinearMap.congr_fun ((h₀ Y).counit_iso_hom (h₁ Y)) v
  have hf₀ : eZ (f₀ v) = linearMap f (eY v) :=
    LinearMap.congr_fun ((h Y).counit_map (h Z) f) v
  have hf₁ : eZ' (f₁ (iY v)) = linearMap f (eY' (iY v)) :=
    LinearMap.congr_fun ((h₁ Y).counit_map (h₁ Z) ((Tw ψ).map f)) (iY v)
  change eZ' (iZ (f₀ v)) = eZ' (f₁ (iY v))
  exact hZ.trans (hf₀.trans ((congrArg (linearMap f) hY).symm.trans hf₁.symm))

include hχ in
/-- The evaluation-preserving twist comparison derives in every degree,
since character twisting is an exact equivalence. -/
def zuckermanDerivedCharacterTwistIso
    (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint) (n : ℕ) :
    zuckermanDerived hP hQ c n ⋙ Tw χ ≅ Tw ψ ⋙ zuckermanDerived hP hQ c n := by
  letI := enoughInjectives hQ
  let eP := (untwistEquivalence χ).symm
  let eQ := (untwistEquivalence ψ).symm
  letI : (Tw χ).IsEquivalence := inferInstanceAs eP.functor.IsEquivalence
  letI : (Tw ψ).IsEquivalence := inferInstanceAs eQ.functor.IsEquivalence
  letI : (Tw χ).PreservesHomology := Functor.preservesHomology_of_preservesEpis_and_kernels _
  letI : (Tw ψ).PreservesHomology := Functor.preservesHomology_of_preservesEpis_and_kernels _
  exact RightDerived.projectionIso (Γ) (Tw χ) (Tw ψ) (zuckermanCharacterTwistIso r hP χ ψ hχ) n

end ClassicalFPP
