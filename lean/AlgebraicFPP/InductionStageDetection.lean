import AlgebraicFPP.InductionStagePBWEvaluation
import AlgebraicFPP.InductionStageCochains
import AlgebraicFPP.RelativeCochainDetection

/-! Nonvanishing of a compact tensor operation from the inducing coefficient. -/
noncomputable section
open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups WithConv
open scoped TensorProduct Classical
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4600
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open Representations RationalComodule RationalInduction
namespace InductionStage
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [R : P.Presentation]
  [FiniteDimensional ℂ g] (Q : InductionStage P B)

local notation "hC" => R.separates
local notation "hB" => Q.ambientPresentation.separates
local notation "K" => P.tangentImagePair R.separates R.conjugate_inclusion
local notation "r" => Q.compact
local notation "M" => Q.restrictedCompactPair
local notation "s" => Q.compactLieRestriction
local notation "hK" => (P.tangentImagePresentation R.separates R.conjugate_inclusion).preservesBracket
local notation "hM" => Q.restrictedCompactPresentation.preservesBracket
local notation "hp" => P.tangentImagePair_adjoint hC R.conjugate_inclusion
local notation "hq" => P.tangentImagePair_restrict_adjoint hC R.conjugate_inclusion Q.compact
local notation "ip" => P.tangentImagePair_inclusion hC R.conjugate_inclusion
local notation "iq" => P.tangentImagePair_restrict_inclusion hC R.conjugate_inclusion Q.compact
local notation "dp" => R.adjoint_differential
local notation "dq" => Q.ambientPresentation.adjoint_differential
local notation "ResK" => P.compactRestrictionFunctor
local notation "ResM" => Q.restrictAmbientToCompact
local notation "H" => (M).tangentImage
local notation "L" => (M).tangentImagePair hB Q.restrictedCompactPresentation.conjugate_inclusion
local notation "hi" => (M).tangentImagePair_adjoint hB Q.restrictedCompactPresentation.conjugate_inclusion
local notation "hinc" => (M).tangentImagePair_inclusion hB Q.restrictedCompactPresentation.conjugate_inclusion
local notation "hder" => Q.restrictedCompactPresentation.adjoint_differential
local notation "hL" => (M).inclusion.surjective_rangeRestrict
local notation "Co" => LieCochain.relativePairCoefficientCochainFunctor
  (H) (M) (L) (hM) (hi) hB (hinc) (hder) (hL)
local notation:max "CoH" n:arg => (Co) ⋙
  HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n
local notation:max "Gᵀ" T:arg => tensorRight (finiteDualModule hB (restrictCompact s T)) hB

attribute [local instance] finiteDimensional_restrictCompact finiteDimensional_restrictCompactFunctor_obj

variable (d : ℕ)
local notation "E" => envelopingPBWPair P R.preservesBracket hC dp d
local notation "E₀" => restrictCompact r E
local notation "Eₖ" => (ResK).obj E
local notation "Eₖ₀" => restrictCompact s Eₖ
local notation "j" => envelopingPBWEmbedding P R.preservesBracket hC dp d

local instance : FiniteDimensional ℂ (E).V :=
  envelopingPBWPair_finite P R.preservesBracket hC dp d
local instance : FiniteDimensional ℂ (E₀).V := inferInstanceAs (FiniteDimensional ℂ (E).V)
local instance : FiniteDimensional ℂ (Eₖ).V := inferInstanceAs (FiniteDimensional ℂ (E).V)
local instance : FiniteDimensional ℂ (Eₖ₀).V := inferInstanceAs (FiniteDimensional ℂ (E).V)

local notation:max "Act" f:arg => Q.compactHom_envelopingPBWAction d f
local notation:max "Φ" Z:arg T:arg => (Gᵀ T).map (Q.cohomologicalCompactPBWCoefficient d Z) ≫
  (restrictCompactTensorDualCompIso s hC hB T Eₖ).hom.app ((ResM).obj Z)
local notation:max "Ψ" Z:arg b:arg => tensorRightFactorMap hB ((ResM).obj Z)
  (finiteDualModuleMap hB ((restrictCompactFunctor s).map b))

local notation:max "T₀" T:arg => restrictCompact s T
local notation:max "ρ" X:arg => (UniversalEnvelopingAlgebra.lift ℂ (X).action).toLinearMap.comp j
local instance (T : Representations.{0} K) [FiniteDimensional ℂ T.V] :
    FiniteDimensional ℂ (tensorProduct T Eₖ hC).V :=
  inferInstanceAs (FiniteDimensional ℂ (T.V ⊗[ℂ] (Eₖ).V))
local notation:max "Eᶜ" n:arg => ⋀[ℂ]^n Q.compactDirections
local notation:max "Bᶜ" T:arg => corestrictRationalComodule Q.compact.coordinate.toCoalgHom (T).coaction
local notation:max "eᶜ" X:arg T:arg => LieCochain.relativePairCochainHomEquiv
  H M L hM hi hB hinc hder ((Gᵀ T).obj ((ResM).obj X))

/-- A nonzero compact multiplicity annihilated by a tensor operator
yields a nonzero relative cochain annihilated by the coefficient map,
provided the target has no cochains in the preceding degree. -/
theorem compactCross_kernel
    (X : Representations.{0} Q.ambientPair) (n : ℕ)
    (T T' : Representations.{0} K) [FiniteDimensional ℂ T.V] [FiniteDimensional ℂ T'.V]
    (b : T' ⟶ tensorProduct T Eₖ hC)
    (hprev : ∀ i, i + 1 = n → ∀ z : (Q.compactCoefficientComplex T' X).X i, z = 0)
    (f : T ⟶ (ResK).obj ((Q.derived n).obj X))
    (hf : f ≠ 0) (hb : b ≫ Act f = 0) :
    ∃ z : (Q.compactCoefficientComplex T X).X n, z ≠ 0 ∧
      LieCochain.relativePairCoefficientMap H M L hM hi hB hinc hder hL (Φ X T ≫ Ψ X b) n z = 0 := by
  let c := Q.compactHomIso T X n
  let c' := Q.compactHomIso T' X n
  let F : Q.compactCoefficientComplex T X ⟶ Q.compactCoefficientComplex T' X :=
    (Co).map (Φ X T ≫ Ψ X b)
  have h : (CoH n).map (Φ X T ≫ Ψ X b) (c.hom f) = 0 :=
    (Q.compactHom_envelopingCrossAction d X n T T' b f).symm.trans
      ((congrArg (fun y ↦ c'.hom y) hb).trans (map_zero _))
  have hx : c.hom f ≠ 0 :=
    fun h₀ ↦ hf (c.toLinearEquiv.injective (h₀.trans (map_zero c.toLinearEquiv).symm))
  exact LieCochain.cochain_kernel_of_class F n hprev (c.hom f) hx h

/-- A compact tensor operator is nonzero on a given multiplicity if
its enveloping-algebra contraction is nonzero on every nonzero exterior
coefficient. Only the preceding degree of the target is required to vanish. -/
theorem compactCross_nonzero
    (X : Representations.{0} Q.ambientPair) (n : ℕ)
    (T T' : Representations.{0} K) [FiniteDimensional ℂ T.V] [FiniteDimensional ℂ T'.V]
    (b : T' ⟶ tensorProduct T Eₖ hC)
    (hprev : ∀ i, i + 1 = n →
      letI := Q.exteriorCompact i
      letI := Bᶜ T'
      letI := tensor ℂ B (Eᶜ i) T'.V
      letI := X.coaction
      ∀ z : Hom ℂ B ((Eᶜ i) ⊗[ℂ] T'.V) X.V, z = 0)
    (hact :
      letI := Q.exteriorCompact n
      letI := Bᶜ T
      letI := tensor ℂ B (Eᶜ n) T.V
      letI := X.coaction
      ∀ z : Hom ℂ B ((Eᶜ n) ⊗[ℂ] T.V) X.V, z ≠ 0 →
        ∃ (w : Eᶜ n) (v' : T'.V),
          TensorProduct.lift ((ρ X).flip ∘ₗ (z.toLinearMap ∘ₗ TensorProduct.mk ℂ _ _ w))
            (linearMap b v') ≠ 0)
    (f : T ⟶ (ResK).obj ((Q.derived n).obj X)) (hf : f ≠ 0) :
    b ≫ Act f ≠ 0 := by
  intro hb
  have h₀ (i : ℕ) (hi₀ : i + 1 = n) (z : (Q.compactCoefficientComplex T' X).X i) : z = 0 := by
    apply (Q.compactCochainEquiv T' X i).injective
    exact (hprev i hi₀ _).trans (map_zero _).symm
  obtain ⟨z,hz,hφ⟩ := Q.compactCross_kernel d X n T T' b h₀ f hf hb
  letI := Q.exteriorCompact n
  letI := Bᶜ T
  letI := tensor ℂ B (Eᶜ n) T.V
  letI := X.coaction
  let u := Q.compactCochainEquiv T X n z
  have hu : u ≠ 0 := fun h ↦ hz ((Q.compactCochainEquiv T X n).injective
    (h.trans (map_zero _).symm))
  obtain ⟨w,v',h⟩ := hact u hu
  let a := ((eᶜ X T n).symm z) w
  have he : u.toLinearMap ∘ₗ TensorProduct.mk ℂ _ _ w =
      tensorDualEval hB (T₀ T) ((ResM).obj X) a :=
    LinearMap.ext fun v ↦ Q.compactCochainEquiv_apply T X n z w v
  have hm : linearMap (Φ X T ≫ Ψ X b) a = 0 :=
    LieCochain.relative_map_zero_eval H M L hM hi hB hinc hder hL (Φ X T ≫ Ψ X b) n z hφ w
  apply h
  rw [he]
  refine (Q.compactPBWCrossCoefficient_eval d X T T' b a v').symm.trans ?_
  exact LinearMap.congr_fun ((congrArg (tensorDualEval hB (T₀ T') ((ResM).obj X)) hm).trans
    (map_zero _)) v'

end InductionStage

end ClassicalFPP
