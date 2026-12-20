import ClassicalFPP.OrdinaryCompactReciprocity
import ClassicalFPP.SectionFourCharacterInductionAdjunction

/-! Character twisting of algebraic induction with its specified counit. -/

noncomputable section

open CategoryTheory

set_option autoImplicit false

namespace ClassicalFPP.SectionFour

universe u

variable {A B g h : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing h] [LieAlgebra ℂ h] {P : AlgebraicPair A g} {Q : AlgebraicPair B h}

private theorem equiv_of_inducing_evaluations
    (j : h →ₗ⁅ℂ⁆ g) (r : A →ₗ[ℂ] B)
    (S T : PairModule.{u} P) (W Z : PairModule.{u} Q)
    (ε : S.V →ₗ[ℂ] W.V) (η : T.V →ₗ[ℂ] Z.V)
    (he : PairModule.IntertwinesRestriction j r S W ε)
    (hη : PairModule.IntertwinesRestriction j r T Z η)
    (hS : ∀ (X : PairModule.{u} P) (f : X.V →ₗ[ℂ] W.V),
      PairModule.IntertwinesRestriction j r X W f →
      ∃! F : X.V →ₗ[ℂ] S.V, X.Intertwines S F ∧ ε.comp F = f)
    (hT : ∀ (X : PairModule.{u} P) (f : X.V →ₗ[ℂ] Z.V),
      PairModule.IntertwinesRestriction j r X Z f →
      ∃! F : X.V →ₗ[ℂ] T.V, X.Intertwines T F ∧ η.comp F = f)
    (e : W ≅ Z) :
    ∃ F : S.V ≃ₗ[ℂ] T.V, S.Intertwines T F.toLinearMap ∧
      η.comp F.toLinearMap = (PairModule.linearMap e.hom).comp ε := by
  let a := PairModule.linearMap e.hom
  let b := PairModule.linearMap e.inv
  have hba : b.comp a = LinearMap.id := congrArg PairModule.linearMap e.hom_inv_id
  have hab : a.comp b = LinearMap.id := congrArg PairModule.linearMap e.inv_hom_id
  obtain ⟨F, ⟨hF, hf⟩, _⟩ :=
    hT S (a.comp ε) (pairRestriction_comp_target j r (PairModule.morphism_intertwines e.hom) he)
  obtain ⟨G, ⟨hG, hg⟩, _⟩ :=
    hS T (b.comp η) (pairRestriction_comp_target j r (PairModule.morphism_intertwines e.inv) hη)
  have hGF : G.comp F = LinearMap.id := by
    obtain ⟨_, _, hu⟩ := hS S ε he
    refine (hu _ ⟨PairModule.intertwines_comp hG hF, ?_⟩).trans
      (hu _ ⟨PairModule.intertwines_id S, LinearMap.comp_id _⟩).symm
    rw [← LinearMap.comp_assoc, hg, LinearMap.comp_assoc, hf, ← LinearMap.comp_assoc, hba,
      LinearMap.id_comp]
  have hFG : F.comp G = LinearMap.id := by
    obtain ⟨_, _, hu⟩ := hT T η hη
    refine (hu _ ⟨PairModule.intertwines_comp hF hG, ?_⟩).trans
      (hu _ ⟨PairModule.intertwines_id T, LinearMap.comp_id _⟩).symm
    rw [← LinearMap.comp_assoc, hf, LinearMap.comp_assoc, hg, ← LinearMap.comp_assoc, hab,
      LinearMap.id_comp]
  exact ⟨LinearEquiv.ofLinearMap F G hFG hGF, hF, hf⟩

/-- Compatible character twists commute with relative algebraic
coinduction and preserve the inducing evaluation through the specified
isomorphism of inducing coefficients. -/
theorem equiv_of_twisted_inducing_evaluations
    (j : h →ₗ⁅ℂ⁆ g) (r : A →ₐ[ℂ] B)
    (ζ : PairCharacter P) (ζ₀ : PairCharacter Q)
    (hc : PairCharactersCompatible ζ ζ₀ j r)
    (S T : PairModule.{u} P) (W Z : PairModule.{u} Q)
    (ε : S.V →ₗ[ℂ] W.V) (η : T.V →ₗ[ℂ] Z.V)
    (he : PairModule.IntertwinesRestriction j r.toLinearMap S W ε)
    (hη : PairModule.IntertwinesRestriction j r.toLinearMap T Z η)
    (hS : ∀ (X : PairModule.{u} P) (f : X.V →ₗ[ℂ] W.V),
      PairModule.IntertwinesRestriction j r.toLinearMap X W f →
      ∃! F : X.V →ₗ[ℂ] S.V, X.Intertwines S F ∧ ε.comp F = f)
    (hT : ∀ (X : PairModule.{u} P) (f : X.V →ₗ[ℂ] Z.V),
      PairModule.IntertwinesRestriction j r.toLinearMap X Z f →
      ∃! F : X.V →ₗ[ℂ] T.V, X.Intertwines T F ∧ η.comp F = f)
    (e : pairCharacterTwist ζ₀ W ≅ Z) :
    ∃ F : S.V ≃ₗ[ℂ] T.V, (pairCharacterTwist ζ S).Intertwines T F.toLinearMap ∧
      η.comp F.toLinearMap = (PairModule.linearMap e.hom).comp ε := by
  refine equiv_of_inducing_evaluations j r.toLinearMap (pairCharacterTwist ζ S) T
    (pairCharacterTwist ζ₀ W) Z ε η
    ((pairCharacterTwist_restriction_iff ζ ζ₀ j r hc S W ε).mpr he) hη ?_ hT e
  intro X f hf
  have hf' := (pairCharacterTwist_move_right_restriction ζ ζ₀ j r hc X W f).mp hf
  obtain ⟨F, hF, hu⟩ := hS (pairCharacterTwist (inversePairCharacter ζ) X) f hf'
  refine ⟨F, ⟨(pairCharacterTwist_move_right ζ X S F).mpr hF.1, hF.2⟩, ?_⟩
  intro G hG
  exact hu G ⟨(pairCharacterTwist_move_right ζ X S G).mp hG.1, hG.2⟩

end ClassicalFPP.SectionFour

open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 420000

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

open ClassicalFPP.SectionFour ClassicalFPP.RationalComodule TauCeti.Comodule

universe u

variable {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A]
    [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [LieRing l] [LieAlgebra ℂ l] {P : AlgebraicPair A g} {L : AlgebraicPair B l}

/-- A character trivial on the compact group preserves the compact coaction. -/
theorem twist_coaction_of_compact_value_one {C k : Type u}
    [CommRing C] [HopfAlgebra ℂ C] [LieRing k] [LieAlgebra ℂ k]
    {Q : AlgebraicPair C k} (ζ : PairCharacter Q) (X : PairModule.{u} Q)
    (hζ : (ζ.value : C) = 1) :
    (pairCharacterTwist ζ X).coaction = X.coaction := by
  have hshift : RationalComodule.shift X.V (1 : C) = LinearMap.id := by
    apply TensorProduct.ext'
    intro x c
    change x ⊗ₜ[ℂ] (c * 1) = x ⊗ₜ[ℂ] c
    rw [mul_one]
  apply TauCeti.Comodule.ext
  change (RationalComodule.shift X.V (ζ.value : C)).comp X.coact = X.coact
  rw [hζ, hshift, LinearMap.id_comp]

variable (N : NormalizedData P L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ χ' : PairCharacter N.parabolicData.parabolicPair) (Z : PairModule.{u} L)

local notation "B₀" => N.parabolicData.parabolicPair
local notation "j" => N.parabolicData.parabolic.incl
local notation "r" => N.parabolicData.compact.coordinate.toAlgHom
local notation "I" => N.inflationFunctor.obj Z
local notation "W" => pairCharacterTwist χ (I)
local notation "W'" => pairCharacterTwist χ' (I)
local notation "S" => (N.parameterFunctor χ hP).obj Z
local notation "S'" => (N.parameterFunctor χ' hP).obj Z

/-- An ambient character trivial on the compact group changes the
normalized parameter by its restricted differential. The resulting
isomorphism preserves both the original compact coaction and evaluation
in the inducing coefficient. -/
theorem parameterEvaluation_equiv_of_parameter_shift
    (ζ : PairCharacter P) (ζ₀ : PairCharacter (B₀))
    (hc : PairCharactersCompatible ζ ζ₀ (j) (r))
    (hζ : (ζ.value : A) = 1) (hχ : (χ.value : B) = 1) (hχ' : (χ'.value : B) = 1)
    (hd : ∀ x, χ'.differential x = χ.differential x + ζ₀.differential x) :
    ∃ F : (S).V ≃ₗ[ℂ] (S').V,
      (pairCharacterTwist ζ (S)).Intertwines (S') F.toLinearMap ∧
      (S').coact.comp F.toLinearMap = (F.toLinearMap.rTensor A).comp (S).coact ∧
      (N.parameterEvaluation hP χ' Z).comp F.toLinearMap = N.parameterEvaluation hP χ Z := by
  let W₀ := pairCharacterTwist ζ₀ (W)
  have hζ₀ : (ζ₀.value : B) = 1 := by rw [← hc.1, hζ, map_one]
  have c₀ : W₀.coaction = Z.coaction :=
    (twist_coaction_of_compact_value_one ζ₀ (W) hζ₀).trans
      (N.parameterFibre_coaction_eq χ Z hχ)
  have c₁ : (W').coaction = Z.coaction := N.parameterFibre_coaction_eq χ' Z hχ'
  have hact (x : N.parabolicData.parabolic) (z : Z.V) : W₀.action x z = (W').action x z := by
    let z₀ : Z.V := (I).action x z
    let z₁ : Z.V := (W).action x z
    have h₀ : z₁ = z₀ + χ.differential x • z := pairCharacterTwist_action χ (I) x z
    have h₁ : (show Z.V from W₀.action x z) = z₁ + ζ₀.differential x • z :=
      pairCharacterTwist_action ζ₀ (W) x z
    have h₂ : (show Z.V from (W').action x z) = z₀ + χ'.differential x • z :=
      pairCharacterTwist_action χ' (I) x z
    have he : z₁ + ζ₀.differential x • z = z₀ + χ'.differential x • z := by
      rw [h₀, hd, add_smul, add_assoc]
    exact h₁.trans (he.trans h₂.symm)
  have hcol : W₀.coact = (W').coact :=
    congrArg (fun c : TauCeti.Comodule ℂ B Z.V ↦ c.coact) (c₀.trans c₁.symm)
  have hid₀ : W₀.Intertwines (W') LinearMap.id := by
    refine ⟨hact, ?_⟩
    let α : Z.V →ₗ[ℂ] Z.V ⊗[ℂ] B := (W').coact
    let β : Z.V →ₗ[ℂ] Z.V ⊗[ℂ] B := W₀.coact
    change α.comp LinearMap.id = (TensorProduct.map LinearMap.id LinearMap.id).comp β
    rw [LinearMap.comp_id, TensorProduct.map_id, LinearMap.id_comp]
    exact hcol.symm
  let e : W₀ ≅ (W') := PairModule.isoOfLinearEquiv (LinearEquiv.refl ℂ Z.V) hid₀
  obtain ⟨F, hF, hε⟩ := equiv_of_twisted_inducing_evaluations (j) (r) ζ ζ₀ hc
    (S) (S') (W) (W') (N.parameterEvaluation hP χ Z) (N.parameterEvaluation hP χ' Z)
    (N.parameterEvaluation_intertwinesRestriction hP χ Z)
    (N.parameterEvaluation_intertwinesRestriction hP χ' Z)
    (N.parameterEvaluation_existsUnique_lift hP χ Z)
    (N.parameterEvaluation_existsUnique_lift hP χ' Z) e
  refine ⟨F, hF, ?_, ?_⟩
  · have hS := congrArg (fun c : TauCeti.Comodule ℂ A (S).V ↦ c.coact)
      (twist_coaction_of_compact_value_one ζ (S) hζ)
    exact hF.2.trans (congrArg ((F.toLinearMap.rTensor A).comp) hS)
  · apply LinearMap.ext
    intro x
    exact LinearMap.congr_fun hε x

/-- The compact identification preserving inducing evaluation carries the
Lie action to its character twist. In particular it preserves the action of
every Lie subalgebra on which the character vanishes. -/
theorem parameterCompactMap_intertwines_of_parameter_shift
    (ζ : PairCharacter P) (ζ₀ : PairCharacter (B₀))
    (hc : PairCharactersCompatible ζ ζ₀ (j) (r))
    (hζ : (ζ.value : A) = 1) (hχ : (χ.value : B) = 1) (hχ' : (χ'.value : B) = 1)
    (hd : ∀ x, χ'.differential x = χ.differential x + ζ₀.differential x)
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (F : (S).V →ₗ[ℂ] (S').V)
    (hF : (S').coact.comp F = (F.rTensor A).comp (S).coact)
    (hε : (N.parameterEvaluation hP χ' Z).comp F = N.parameterEvaluation hP χ Z) :
    (pairCharacterTwist ζ (S)).Intertwines (S') F := by
  obtain ⟨G, hG, hGco, hGε⟩ := N.parameterEvaluation_equiv_of_parameter_shift
    hP χ χ' Z ζ ζ₀ hc hζ hχ hχ' hd
  let _ := (S).coaction
  let _ := (S').coaction
  let f : TauCeti.Comodule.Hom ℂ A (S).V (S').V := ⟨F, hF.symm⟩
  let g : TauCeti.Comodule.Hom ℂ A (S).V (S').V := ⟨G.toLinearMap, hGco.symm⟩
  have hfg : f = g := by
    apply N.parameterEvaluationCompactHom_injective hP χ' Z hspan (S).coaction
    let _ : TauCeti.Comodule ℂ B (S).V := Corestrict N.parabolicData.compact.coordinate.toCoalgHom
    let _ := (W').coaction
    apply TauCeti.Comodule.Hom.ext
    intro x
    change N.parameterEvaluation hP χ' Z (F x) = N.parameterEvaluation hP χ' Z (G x)
    exact (LinearMap.congr_fun hε x).trans (LinearMap.congr_fun hGε x).symm
  have hFG : F = G.toLinearMap := congrArg TauCeti.Comodule.Hom.toLinearMap hfg
  exact hFG.symm ▸ hG

end ClassicalFPP.OrdinaryInduction.NormalizedData




