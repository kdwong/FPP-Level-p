import ClassicalFPP.SectionFourRelativeNormalizedInduction
import ClassicalFPP.PairTrivialCoefficients
import ClassicalFPP.SectionFourNormalizedStagesInput
import ClassicalFPP.SectionFourInversePairCharacter
import ClassicalFPP.SectionFourOriginalAmbientParameterSpectrum
import ClassicalFPP.SectionFourOriginalBottomInput
import ClassicalFPP.InjectiveCorestriction

/-! The common ordinary-induction correspondence of Salamanca-Riba and
Vogan, Proposition 4.2 and Theorem 4.3, with the separately supplied
fine-principal-series existence assertion of Proposition 4.1(c).

All external assertions below are propositions supplied to applications.
No axiom asserting any of these propositions is introduced. Ordinary
normalization uses the half-density character, whereas normalized
cohomological induction uses the full nilradical determinant.
-/

noncomputable section
open CategoryTheory
open scoped TensorProduct
set_option maxHeartbeats 700000
set_option maxRecDepth 2048

namespace ClassicalFPP.OrdinaryInduction

open SectionFour
universe u

variable {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l]

/-- The actual relative real parabolic and its positive modular half-density.
The latter is trivial on the compact inducing group. Its differential is
half the adjoint trace on the kernel of the projection to the discrete
Levi. This kernel is the solvable real inducing radical `A N`; its split
Cartan summand contributes zero to the trace. -/
structure NormalizedData (P : AlgebraicPair A g) (L : AlgebraicPair B l) where
  parabolicData : RelativeNormalizedInductionData P L
  halfDensity : PairCharacter parabolicData.parabolicPair
  compact_trivial : (halfDensity.value : B) = 1
  halfTrace : ∀ x, halfDensity.differential x = (1 / 2 : ℂ) *
    LinearMap.trace ℂ parabolicData.radical.V (parabolicData.radical.action x)

/-- Character twisting on the actual category of algebraic pair modules. -/
def characterTwistFunctor {P : AlgebraicPair B l} (χ : PairCharacter P) :
    PairModule.{u} P ⥤ PairModule.{u} P where
  obj := pairCharacterTwist χ
  map {X Y} f := PairModule.ofMap (PairModule.linearMap (X := X) (Y := Y) f)
    ((pairCharacterTwist_intertwines_iff χ _ _ _).mpr (PairModule.morphism_intertwines f))
  map_id _ := PairModule.hom_ext rfl
  map_comp _ _ := PairModule.hom_ext rfl

instance {P : AlgebraicPair B l} (χ : PairCharacter P) :
    (characterTwistFunctor χ).Additive where
  map_add := by intros; apply PairModule.hom_ext; rfl

namespace NormalizedData

variable {P : AlgebraicPair A g} {L : AlgebraicPair B l} (N : NormalizedData P L)

/-- Inflation of the inducing representation followed by the actual
ordinary half-density normalization. -/
def inflationFunctor : PairModule.{u} L ⥤ PairModule.{u} N.parabolicData.parabolicPair :=
  PairModule.restrictLieFunctor N.parabolicData.projection
    N.parabolicData.projection_inclusion N.parabolicData.projection_adjoint ⋙
      characterTwistFunctor N.halfDensity

/-- Normalized ordinary algebraic coinduction before taking compact-finite vectors. -/
def coinductionFunctor : PairModule.{u} L ⥤ PairModule.{u} N.parabolicData.ambientPair :=
  N.inflationFunctor ⋙ RationalCoinduction.lieCoinductionFunctor
    N.parabolicData.parabolic N.parabolicData.ambientPair N.parabolicData.parabolicPair
    N.parabolicData.ambient_bracket N.parabolicData.parabolic_adjoint
    N.parabolicData.parabolic_inclusion

/-- The Harish--Chandra module of normalized ordinary parabolic induction:
normalized coinduction followed by the ordinary Zuckerman functor. -/
def functor (hP : EnvelopingCoaction.PreservesBracket P.adjoint) :
    PairModule.{u} L ⥤ PairModule.{u} P :=
  N.coinductionFunctor ⋙ PairModule.zuckermanFunctor hP
    N.parabolicData.compact.coordinate.toCoalgHom.toLinearMap

/-- Ordinary normalized induction with the specified actual inducing
character, before and after taking compact-finite vectors. -/
def parameterFunctor (χ : PairCharacter N.parabolicData.parabolicPair)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint) :
    PairModule.{u} L ⥤ PairModule.{u} P :=
  N.inflationFunctor ⋙ characterTwistFunctor χ ⋙ RationalCoinduction.lieCoinductionFunctor
    N.parabolicData.parabolic N.parabolicData.ambientPair N.parabolicData.parabolicPair
    N.parabolicData.ambient_bracket N.parabolicData.parabolic_adjoint
    N.parabolicData.parabolic_inclusion ⋙ PairModule.zuckermanFunctor hP
      N.parabolicData.compact.coordinate.toCoalgHom.toLinearMap

instance (χ : PairCharacter N.parabolicData.parabolicPair)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint) : (N.parameterFunctor χ hP).Additive := by
  letI := (RationalCoinduction.lieCoinductionAdjunction N.parabolicData.parabolic
    N.parabolicData.ambientPair N.parabolicData.parabolicPair N.parabolicData.ambient_bracket
    N.parabolicData.parabolic_adjoint N.parabolicData.parabolic_inclusion).right_adjoint_additive
  unfold parameterFunctor inflationFunctor
  infer_instance

end NormalizedData

/-- The continuous parameter is an actual character on the ordinary real
parabolic. Its differential is evaluation on the specified surjective
split-Cartan projection; its compact restriction is trivial. -/
structure SplitData {P : AlgebraicPair A g} {L : AlgebraicPair B l}
    (N : NormalizedData P L) (a : Type u) [AddCommGroup a] [Module ℂ a] where
  projection : N.parabolicData.parabolic →ₗ[ℂ] a
  projection_surjective : Function.Surjective projection
  character : Module.Dual ℂ a → PairCharacter N.parabolicData.parabolicPair
  compact_trivial : ∀ ν, ((character ν).value : B) = 1
  differential : ∀ ν x, (character ν).differential x = ν (projection x)

/-- A finite irreducible compact-Cartan representation of the specified
scalar differential. The compact Cartan may have nonabelian components. -/
def IsFineAt {T : AlgebraicPair B l} (γ : PairModule.{u} T)
    (weight : Module.Dual ℂ l) : Prop :=
  Module.Finite ℂ γ.V ∧ γ.IsIrreducible ∧ ∀ x v, γ.action x v = weight x • v

/-- The character in SRV, Proposition 4.2(a)--(b), gives the stated
differential shift on the same finite representation space. -/
theorem fine_twist {T : AlgebraicPair B l} (τ : PairCharacter T)
    (source target : Module.Dual ℂ l)
    (hτ : ∀ x, τ.differential x = target x - source x)
    (γ : PairModule.{u} T) (hγ : IsFineAt γ source) :
    IsFineAt (pairCharacterTwist τ γ) target := by
  refine ⟨hγ.1, pairCharacterTwist_irreducible τ γ hγ.2.1, ?_⟩
  change ∀ (x : l) (v : γ.V), (pairCharacterTwist τ γ).action x v = target x • v
  intro x v
  rw [pairCharacterTwist_action τ γ x v, hγ.2.2, hτ, ← add_smul]
  congr 1
  ring

/-- Every target fine representation is obtained by the same actual
character twist. Thus this operation gives a bijection on isomorphism
classes of fine representations, with inverse the inverse-character twist. -/
theorem fine_twist_surjective {T : AlgebraicPair B l} (τ : PairCharacter T)
    (source target : Module.Dual ℂ l)
    (hτ : ∀ x, τ.differential x = target x - source x)
    (γ : PairModule.{u} T) (hγ : IsFineAt γ target) :
    ∃ γ₀ : PairModule.{u} T, IsFineAt γ₀ source ∧ Nonempty (pairCharacterTwist τ γ₀ ≅ γ) := by
  refine ⟨pairCharacterTwist (inversePairCharacter τ) γ, ?_, ?_⟩
  · apply fine_twist (inversePairCharacter τ) target source _ γ hγ
    intro x
    change -τ.differential x = _
    rw [hτ]
    ring
  · exact ⟨PairModule.isoOfLinearEquiv (LinearEquiv.refl ℂ γ.V)
      (pairCharacterTwist_reverse_inverse_intertwines τ γ).1⟩

section ZeroFinePrincipal

open LieAlgebra Langlands.RealCoveringGroups
variable (r : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) :=
  isKilling_complexification
local notation "P₀" => originalSymplecticCartanPair r
local notation "D₀" => originalNativeCompactWeightData r
local notation "b₀" => originalNativeFullWeightBasis r

variable {B₀ t : Type} [CommRing B₀] [HopfAlgebra ℂ B₀]
  [LieRing t] [LieAlgebra ℂ t] (T : AlgebraicPair B₀ t)

/-- Structural ordinary-induction coordinates for a zero-content original
symplectic factor. The compact inducing Cartan is finite. Its continuous
parameter acts through the actual split projection in `split`.
Applications must construct these data from the original minimal real
parabolic; the existence assertion below does not construct that geometry. -/
structure ZeroFinePrincipalData where
  induction : NormalizedData (P₀).algebraicPair T
  split : SplitData induction (Fin r → ℂ)
  finite_compact : FiniteDimensional ℂ B₀
  compact_lie_zero : ∀ x : t, x = 0
  cayley : Matrix.symplecticGroup (Fin r) ℂ
  cartanLift : originalNativeFullCartan r →ₗ⁅ℂ⁆ induction.parabolicData.parabolic
  cartan_split : ∀ H, split.projection (cartanLift H) = originalNativeFullCartanCoordinates r H
  cartan_conjugation : ∀ H,
    ((originalNativeSymplecticMatrixCoordinates r).lie
      ((cartanLift H : induction.parabolicData.parabolic) :
        ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ)).val =
      (cayley : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ) *
        ((originalNativeSymplecticMatrixCoordinates r).lie H.val).val *
          ((cayley⁻¹ : Matrix.symplecticGroup (Fin r) ℂ) :
            Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ)
  cartan_real : ∀ x : Fin r → ℝ, ∃ Y : LieAlgebra.Symplectic.sp (Fin r) ℝ,
    ((cartanLift (originalNativeFullCartanParameter r x) : induction.parabolicData.parabolic) :
      ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) = (1 : ℂ) ⊗ₜ[ℝ] Y
  parabolic_support : ∀ X : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ,
    X ∈ induction.parabolicData.parabolic ↔
      ∀ i j : Fin r ⊕ Fin r,
        signedRealDiagonal (fun k : Fin r ↦ (r : ℝ) - k.val) i <
          signedRealDiagonal (fun k : Fin r ↦ (r : ℝ) - k.val) j →
        (((cayley⁻¹ : Matrix.symplecticGroup (Fin r) ℂ) :
          Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ) *
            ((originalNativeSymplecticMatrixCoordinates r).lie X).val *
              (cayley : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ)) i j = 0

namespace ZeroFinePrincipalData

variable {r T} (N : ZeroFinePrincipalData r T)

/-- The actual normalized fine principal-series Harish--Chandra module
at the specified continuous inducing character. -/
def principal (γ : PairModule.{0} T) (ν : Module.Dual ℂ (Fin r → ℂ)) :
    PairModule.{0} (P₀).algebraicPair :=
  (N.induction.parameterFunctor (N.split.character ν) (P₀).preservesBracket).obj γ

/-- Coordinates of the actual split inducing differential. -/
def splitCoordinate (ν : Module.Dual ℂ (Fin r → ℂ)) (i : Fin r) : ℂ :=
  ν (Pi.single i 1)

/-- The parameter `(0,ν)` in the fixed original native Cartan frame.
Its coordinates are defined from the split inducing character, independently
of every infinitesimal parameter of a selected constituent. -/
def parameterWeight (ν : Module.Dual ℂ (Fin r → ℂ)) :
    Module.Dual ℂ (originalNativeFullCartan r) :=
  (b₀).equivFun.symm (splitCoordinate ν)

theorem parameterWeight_coordinates (ν : Module.Dual ℂ (Fin r → ℂ)) (i : Fin r) :
    (b₀).repr (parameterWeight ν) i = splitCoordinate ν i :=
  congrFun ((b₀).equivFun.apply_symm_apply (splitCoordinate ν)) i

/-- Actual occurrence of the fine inducing character in the restriction
of the prescribed compact type to the finite compact inducing Cartan. -/
def FineOccurs (γ : PairModule.{0} T)
    (δ : CompactType (compactSymplecticCoordinateAlgebra r)) : Prop :=
  ∃ f : γ.V →ₗ[ℂ] (Fin δ.dim → ℂ), f ≠ 0 ∧
    (corestrictRationalComodule N.induction.parabolicData.compact.coordinate.toCoalgHom
      δ.action).coact.comp f = (f.rTensor B₀).comp γ.coact

/-- The zero-compact-parameter specialization of the separately authorized
SRV Proposition 4.1(c). For the GIVEN original irreducible module and each
occurring fine character, it supplies a genuine split parameter, an actual
principal-series subquotient realization of the SAME module, and its exact
Harish--Chandra parameter `(0,ν)`. No assertion is made here for modules
identified only by lowest weights or central characters. This proposition
is an external input; no axiom asserting it is introduced. -/
def Proposition41cStatement : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (Y : HCModule (P₀) V)
    (μ : Fin r → ℤ) (hμ : Antitone μ)
    (δ : CompactType (compactSymplecticCoordinateAlgebra r)),
    Y.IsIrreducible → (D₀).IsLowest Y.compactAction δ →
    (D₀).IsHighestWeight δ (originalNativeCompactWeight r (fun i ↦ (μ i : ℂ))) →
    IsCompactParameter μ 0 →
    ∀ (γ : PairModule.{0} T), IsFineAt γ 0 → Module.finrank ℂ γ.V = 1 → N.FineOccurs γ δ →
      ∃ ν : Module.Dual ℂ (Fin r → ℂ),
        SectionThree.IsPairSubquotient Y.toPairModule (N.principal γ ν) ∧
          Y.HasInfinitesimalCharacter
            ((originalLowestPositiveCartan r μ hμ).centralCharacter (parameterWeight ν))

/-- The authorized principal-series existence theorem identifies the
absolute residual spectrum with genuine split inducing coordinates.
Reality is deduced from the given real infinitesimal parameter. -/
theorem exists_actual_split_parameter_absoluteSpectrum
    (h41 : N.Proposition41cStatement)
    {V : Type} [AddCommGroup V] [Module ℂ V] (Y : HCModule (P₀) V)
    (μ : Fin r → ℤ) (hμ : Antitone μ)
    (δ : CompactType (compactSymplecticCoordinateAlgebra r))
    (hY : Y.IsIrreducible) (hlow : (D₀).IsLowest Y.compactAction δ)
    (hδ : (D₀).IsHighestWeight δ (originalNativeCompactWeight r (fun i ↦ (μ i : ℂ))))
    (hzero : IsCompactParameter μ 0)
    (γ : PairModule.{0} T) (hγ : IsFineAt γ 0)
    (hdim : Module.finrank ℂ γ.V = 1) (hocc : N.FineOccurs γ δ)
    (ψ : Module.Dual ℂ (originalNativeFullCartan r))
    (hψ : Y.HasInfinitesimalCharacter ((originalLowestPositiveCartan r μ hμ).centralCharacter ψ))
    (hreal : ∀ i, ((b₀).repr ψ i).im = 0) :
    ∃ ν : Module.Dual ℂ (Fin r → ℂ),
      SectionThree.IsPairSubquotient Y.toPairModule (N.principal γ ν) ∧
      (∀ i, (splitCoordinate ν i).im = 0) ∧
      coordinateAbsoluteRealSpectrum (b₀) ψ =
        Finset.univ.val.map (fun i ↦ |(splitCoordinate ν i).re|) := by
  obtain ⟨ν, hselected, hν⟩ := h41 V Y μ hμ δ hY hlow hδ hzero γ hγ hdim hocc
  letI : Nontrivial V := hY.1
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have he : (originalLowestPositiveCartan r μ hμ).centralCharacter ψ =
      (originalLowestPositiveCartan r μ hμ).centralCharacter (parameterWeight ν) := by
    ext z
    exact smul_left_injective ℂ hv ((hψ z v).symm.trans (hν z v))
  obtain ⟨hνreal, hspectrum⟩ := originalNative_centralCharacter_real_absoluteSpectrum
    r μ hμ (parameterWeight ν) ψ he.symm hreal
  refine ⟨ν, hselected, ?_, hspectrum.symm.trans ?_⟩
  · simpa only [parameterWeight_coordinates] using hνreal
  · unfold coordinateAbsoluteRealSpectrum
    congr 1
    funext i
    rw [parameterWeight_coordinates]

end ZeroFinePrincipalData

end ZeroFinePrincipal

end ClassicalFPP.OrdinaryInduction
