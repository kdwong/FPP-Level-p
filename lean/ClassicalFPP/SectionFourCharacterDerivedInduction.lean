import SharedGK.CharacterTwists.CharacterAdjunction

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour

universe u

variable {A B g : Type*} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]

/-- A cochain complex twisted term by term, with exactly the same differentials. -/
def twistPairCochain (χ : PairCharacter P) (J : Representations.Cochain.{u} P) :
    Representations.Cochain.{u} P where
  term n := pairCharacterTwist χ (J.term n)
  d := J.d
  intertwines n := (pairCharacterTwist_intertwines_iff χ (J.term n) (J.term (n + 1)) (J.d n)).mpr
    (J.intertwines n)
  square_zero := J.square_zero

private theorem twistPairCochain_boundaries (χ : PairCharacter P) (J : Representations.Cochain.{u} P)
    (n : ℕ) : (twistPairCochain χ J).boundaries n = J.boundaries n := by
  cases n <;> rfl

/-- An actual injective resolution remains an injective resolution after
twisting, with its original augmentation and all its original linear maps. -/
def twistPairInjectiveResolution (χ : PairCharacter P) (X : Representations.{u} P)
    (I : Representations.InjectiveResolution.{u} X) :
    Representations.InjectiveResolution.{u} (pairCharacterTwist χ X) where
  toCochain := twistPairCochain χ I.toCochain
  augmentation := I.augmentation
  augmentation_intertwines :=
    (pairCharacterTwist_intertwines_iff χ X (I.term 0) I.augmentation).mpr I.augmentation_intertwines
  augmentation_injective := I.augmentation_injective
  exact_zero := I.exact_zero
  exact_succ := I.exact_succ
  injective n := pairCharacterTwist_injective χ (I.term n) (I.injective n)

/-- The original cycle inclusion and cohomology quotient map exhibit
the cohomology of the twisted complex, including the full quotient. -/
theorem pairCharacterTwist_cohomology (χ : PairCharacter P) (J : Representations.Cochain.{u} P)
    (n : ℕ) (X : Representations.{u} P) (hX : J.IsCohomology n X) :
    (twistPairCochain χ J).IsCohomology n (pairCharacterTwist χ X) := by
  obtain ⟨Z, i, p, hi, hp, hii, hcycle, hps, hboundary⟩ := hX
  refine ⟨pairCharacterTwist χ Z, i, p,
    (pairCharacterTwist_intertwines_iff χ Z (J.term n) i).mpr hi,
    (pairCharacterTwist_intertwines_iff χ Z X p).mpr hp,
    hii, hcycle, hps, ?_⟩
  rw [twistPairCochain_boundaries]
  exact hboundary

/-- Compatible character twists commute with the actual right-derived
Zuckerman functor in every degree, retaining the chosen resolution,
the termwise adjunction maps, and the original cohomology quotient. -/
theorem pairCharacterTwist_derivedZuckerman (χ : PairCharacter P) (ψ : PairCharacter Q)
    (r : A →ₐ[ℂ] B) (hc : PairCharactersCompatible χ ψ LieHom.id r)
    (n : ℕ) (M : Representations.{u} Q) (X : Representations.{u} P)
    (hX : Representations.IsDerivedZuckerman r.toLinearMap n M X) :
    Representations.IsDerivedZuckerman r.toLinearMap n
      (pairCharacterTwist ψ M) (pairCharacterTwist χ X) := by
  obtain ⟨I, J, e, he, hchain, hcohomology⟩ := hX
  refine ⟨twistPairInjectiveResolution ψ M I, twistPairCochain χ J, e,
    ?_, hchain, pairCharacterTwist_cohomology χ J n X hcohomology⟩
  intro j
  exact pairCharacterTwist_zuckerman χ ψ r hc (I.term j) (J.term j) (e j) (he j)

end ClassicalFPP.SectionFour
