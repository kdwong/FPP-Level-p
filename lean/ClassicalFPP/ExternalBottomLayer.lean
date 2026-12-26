import ClassicalFPP.SectionThreeGoodRangeRealization
import ClassicalFPP.ExternalHermitianCriterion
import ClassicalFPP.NoncompactRadicalCoaction
import ClassicalFPP.ParabolicPairConjugation
import ClassicalFPP.CohomologicalBottomLayerMap

/-! The statement of Theorem 2.3 for the algebraic Cartan pair of the paper. -/

noncomputable section

open CategoryTheory LieAlgebra Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical

namespace ClassicalFPP

open RationalComodule

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A₀ g₀}

local notation "𝔤" => ℂ ⊗[ℝ] g₀

/-- A finite-dimensional simple rational type of the compact Levi. -/
structure LeviCompactType (B : Type u) [CommRing B] [HopfAlgebra ℂ B] where
  dim : ℕ
  action : TauCeti.Comodule ℂ B (Fin dim → ℂ)
  simple :
    letI := action
    Nontrivial (Fin dim → ℂ) ∧
      ∀ S : TauCeti.Subcomodule ℂ B (Fin dim → ℂ), S = ⊥ ∨ S = ⊤

namespace LeviCompactType

variable (τ : LeviCompactType B) {W : Type u} [AddCommGroup W] [Module ℂ W]
  (c : TauCeti.Comodule ℂ B W)

def Occurs : Prop :=
  letI := τ.action
  letI := c
  ∃ f : TauCeti.Comodule.Hom ℂ B (Fin τ.dim → ℂ) W, f.toLinearMap ≠ 0

def isotypic : Submodule ℂ W :=
  letI := τ.action
  letI := c
  ⨆ f : TauCeti.Comodule.Hom ℂ B (Fin τ.dim → ℂ) W, LinearMap.range f.toLinearMap

end LeviCompactType

/-- The compact Cartan in the chosen full Cartan and in the compact Levi.
The inclusion and tangent map identify actual Lie algebra elements.
The full positive roots restrict to the chosen positive roots on the
compact Cartan, where the half-sum retains restricted-root multiplicities. -/
structure BottomLayerCartan (D : CompactWeightData P)
    (Q : ProperThetaStableParabolic P B) where
  ambientPoints : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)
  leviPoints : AlgebraicPointsSeparate B
  ambientConnected : ∀ e : ℂ ⊗[ℝ] A₀, e * e = e → e = 0 ∨ e = 1
  leviConnected : ∀ e : B, e * e = e → e = 0 ∨ e = 1
  realAdjoint : P.AdjointDefinedOverReal
  includeCompact : D.h →ₗ[ℂ] Q.C.h
  include_eq : ∀ T, (includeCompact T : 𝔤) = ((T : P.k) : 𝔤)
  projectCompact : Q.C.h →ₗ[ℂ] D.h
  project_eq : ∀ T, ((projectCompact T : P.k) : 𝔤) =
    (1 / 2 : ℂ) • ((T : 𝔤) + P.theta.toLinearMap.baseChange ℂ (T : 𝔤))
  tangent : D.h →ₗ[ℂ] AlgebraicGroupLieAlgebra ℂ B
  tangent_eq : ∀ T, (Q.leviPair.inclusion (tangent T) : 𝔤) = ((T : P.k) : 𝔤)
  compactGrading : D.h
  grading_eq : includeCompact compactGrading = Q.grading
  positiveElement : D.h
  regular : ∀ α : Q.C.h.root, (Q.C.rootSystem.root α).comp includeCompact ≠ 0 →
    (α.1 (includeCompact positiveElement)).re ≠ 0
  positive_full : ∀ α : Q.C.h.root, (Q.C.rootSystem.root α).comp includeCompact ≠ 0 →
    (Q.C.rootBase.IsPos α ↔ 0 < (α.1 (includeCompact positiveElement)).re)
  positive_compact : ∀ α : D.h.root,
    (0 < (α.1 positiveElement).re ↔ 0 < (α.1 D.positiveElement).re)
  form : Q.C.rootSystem.InvariantForm
  form_agrees : ∀ μ ν : Module.Dual ℂ D.h,
    (∀ T : D.h, ∀ Y : P.kReal,
      ((T : P.k) : 𝔤) = Complex.I ⊗ₜ[ℝ] (Y : g₀) → (μ T).im = 0) →
    (∀ T : D.h, ∀ Y : P.kReal,
      ((T : P.k) : 𝔤) = Complex.I ⊗ₜ[ℝ] (Y : g₀) → (ν T).im = 0) →
    D.weightForm μ ν = (form.form (μ.comp projectCompact) (ν.comp projectCompact)).re

namespace BottomLayerCartan

variable {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  (C : BottomLayerCartan D Q)

abbrev Weight (_C : BottomLayerCartan D Q) := Module.Dual ℂ D.h

def root (α : Q.C.h.root) : C.Weight := (Q.C.rootSystem.root α).comp C.includeCompact

def IsRealWeight (μ : C.Weight) : Prop :=
  ∀ T : D.h, ∀ Y : P.kReal,
    ((T : P.k) : 𝔤) = Complex.I ⊗ₜ[ℝ] (Y : g₀) → (μ T).im = 0

def Dominant (roots : Q.C.h.root → Prop) (μ : C.Weight) : Prop :=
  C.IsRealWeight μ ∧ ∀ α, roots α → Q.C.rootBase.IsPos α → 0 ≤ D.weightForm μ (C.root α)

def IsProjection (roots : Q.C.h.root → Prop) (ν target : C.Weight) : Prop :=
  C.Dominant roots target ∧
    ∀ η, C.Dominant roots η → D.weightForm (ν - target) (ν - target) ≤ D.weightForm (ν - η) (ν - η)

/-- Half the sum of the positive restricted roots, counted with multiplicity. -/
def rho (roots : Q.C.h.root → Prop) : C.Weight :=
  (1 / 2 : ℂ) • ∑ α ∈ Finset.univ.filter (fun α ↦ roots α ∧ Q.C.rootBase.IsPos α), C.root α

def IsLambdaA (μ lambdaA : C.Weight) : Prop :=
  C.Dominant (fun _ ↦ True) (μ + 2 • D.rho) ∧
    C.IsProjection (fun _ ↦ True) (μ + 2 • D.rho - C.rho (fun _ ↦ True)) lambdaA

/-- Inclusion of the parabolic defined by `lambdaA` in `Q.q`, root by root. -/
def ContainsLambdaAParabolic (lambdaA : C.Weight) : Prop :=
  ∀ α : Q.C.h.root, 0 ≤ D.weightForm lambdaA (C.root α) → 0 ≤ (α.1 Q.grading).re

def compactDominant (μ : C.Weight) : Prop :=
  C.IsRealWeight μ ∧ ∀ α : D.h.root, 0 < (α.1 D.positiveElement).re →
    0 ≤ (μ (D.coroot α)).re

def leviRhoCompact : C.Weight :=
  (1 / 2 : ℂ) • ∑ α ∈ Finset.univ.filter (fun α : D.h.root ↦
    0 < (α.1 D.positiveElement).re ∧ α.1 C.compactGrading = 0), α.1.toLinear

def IsLeviLambdaA (ξ target : C.Weight) : Prop :=
  let roots := fun α : Q.C.h.root ↦ (α.1 Q.grading).re = 0
  C.Dominant roots (ξ + 2 • C.leviRhoCompact) ∧
    C.IsProjection roots (ξ + 2 • C.leviRhoCompact - C.rho roots) target

/-- The actual weight of the determinant line of `𝔲 ∩ 𝔭`. -/
def noncompactShift : C.Weight :=
  letI := Q.noncompactRadicalCoaction C.ambientPoints C.leviPoints
  (LinearMap.trace ℂ Q.noncompactRadicalSubspace).comp
    ((RationalComodule.lieAction (B := B) Q.noncompactRadicalSubspace).toLinearMap.comp C.tangent)

def IsLeviHighestWeight (τ : LeviCompactType B) (ξ : C.Weight) : Prop :=
  letI := τ.action
  let act := RationalComodule.lieAction (B := B) (Fin τ.dim → ℂ)
  ∃ v : Fin τ.dim → ℂ, v ≠ 0 ∧ (∀ T, act (C.tangent T) v = ξ T • v) ∧
    ∀ Y : AlgebraicGroupLieAlgebra ℂ B,
      Q.ambientPair.inclusion Y ∈
        (positiveRootSubalgebra D.h D.positiveElement).map P.k.incl → act Y v = 0

def IsLeviLowest (Z : GKModule.{u} Q.leviPair) (τ : LeviCompactType B)
    (ξ : C.Weight) : Prop :=
  τ.Occurs Z.coaction ∧ C.IsLeviHighestWeight τ ξ ∧
    ∀ (σ : LeviCompactType B) η, σ.Occurs Z.coaction → C.IsLeviHighestWeight σ η →
      D.weightForm (ξ + 2 • C.leviRhoCompact) (ξ + 2 • C.leviRhoCompact) ≤
        D.weightForm (η + 2 • C.leviRhoCompact) (η + 2 • C.leviRhoCompact)

end BottomLayerCartan

/-- An embedding of a specified bottom-layer summand with its Hermitian
form. The common scale accounts for independently normalized forms. -/
structure BottomLayerFormEmbedding {W : Type u} [AddCommGroup W] [Module ℂ W]
    (b : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (c : ℝ) (S : Submodule ℂ W) (T : Submodule ℂ V) where
  map : S →ₗ[ℂ] T
  injective : Function.Injective map
  form_eq : ∀ v w : S, H (map v : V) (map w : V) = (c : ℂ) * b (v : W) (w : W)

/-- A realization of the selected constituent by a submodule and a quotient
of normalized middle-degree cohomological induction. -/
structure BottomLayerSubquotient (Q : ProperThetaStableParabolic P B)
    (Z : GKModule.{u} Q.leviPair) (X : HarishChandraAction P V) where
  source : GKModule.{u} P.pairCoordinates
  inclusion : source ⟶ Q.rightCohomologicalInduction Q.degree Z
  quotient : source ⟶ X.toGKModule
  injective : Function.Injective (GKModule.linearMap inclusion)
  surjective : Function.Surjective (GKModule.linearMap quotient)

/-- The image of the actual compact bottom-layer map in the selected
constituent, obtained by intersecting its range with the selected submodule
before passing to the quotient. -/
def BottomLayerSubquotient.bottomLayerImage {Q : ProperThetaStableParabolic P B}
    {Z : GKModule.{u} Q.leviPair} {X : HarishChandraAction P V} (S : BottomLayerSubquotient Q Z X)
    (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B) : Submodule ℂ V :=
  let f := GKModule.linearMap (Q.rightCohomologicalInductionBottomLayerMap hC Z hB)
  ((LinearMap.range f).comap (GKModule.linearMap S.inclusion)).map
    (GKModule.linearMap S.quotient)

/-- The actual selected Levi datum and its lowest-type correspondence.
The infinitesimal-character clause fixes the normalization of the inducing
parameter when applying the good-range inequalities. -/
structure CorrespondingLeviDatum {D : CompactWeightData P}
    {Q : ProperThetaStableParabolic P B} (C : BottomLayerCartan D Q)
    (X : HarishChandraAction P V) (μ lambdaA : C.Weight) extends SectionThree.SelectedCohomologicalDatum Q X where
  realization : BottomLayerSubquotient Q inducing X
  lowestType : LeviCompactType B
  lowestWeight : C.Weight
  lowest : C.IsLeviLowest inducing lowestType lowestWeight
  levi_lambda : C.IsLeviLambdaA lowestWeight (lambdaA - Q.rhoU.comp C.includeCompact)
  weight_shift : μ = lowestWeight + C.noncompactShift
  character_shift : X.HasInfinitesimalCharacter (Q.C.centralCharacter (parameter + Q.rhoU))
  lowest_correspondence : ∀ τ ξ, C.IsLeviLowest inducing τ ξ →
    ∃ σ : CompactType A₀, D.IsHighestWeight σ (ξ + C.noncompactShift) ∧
      D.IsLowest X.compactAction σ ∧
      ∃ f : τ.isotypic inducing.coaction →ₗ[ℂ] σ.isotypic X.compactAction,
        Function.Injective f ∧ ∀ v, (f v : V) ∈ realization.bottomLayerImage C.ambientPoints C.leviPoints
  lowest_inverse : ∀ σ η, D.IsLowest X.compactAction σ → D.IsHighestWeight σ η →
    ∃ τ ξ, C.IsLeviLowest inducing τ ξ ∧ η = ξ + C.noncompactShift

namespace CorrespondingLeviDatum

variable {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  {C : BottomLayerCartan D Q} {X : HarishChandraAction P V} {μ lambdaA : C.Weight}
  (Z : CorrespondingLeviDatum C X μ lambdaA)

abbrev LeviForm := Z.inducing.InvariantHermitianForm (Q.leviPairConjugation C.realAdjoint)

def HermiticityPreserved : Prop :=
  X.IsHermitian ↔ ∃ b : Z.LeviForm, b.toForm.Nondegenerate

/-- The signature inclusion is simultaneous for all dominant shifted
types and uses a single normalization of the two invariant forms. -/
def HasBottomLayerSignatures : Prop :=
  ∀ (H : X.InvariantHermitianForm) (b : Z.LeviForm),
    H.Nondegenerate → b.toForm.Nondegenerate → ∃ c : ℝ, c ≠ 0 ∧
      ∀ (τ : LeviCompactType B) (Δ : C.Weight), τ.Occurs Z.inducing.coaction →
        C.IsLeviHighestWeight τ (Z.lowestWeight + Δ) → C.compactDominant (μ + Δ) →
        (∃ σ : CompactType A₀, D.IsHighestWeight σ (μ + Δ) ∧ σ.Occurs X.compactAction) ∧
        ∀ σ : CompactType A₀, D.IsHighestWeight σ (μ + Δ) →
          ∃ e : BottomLayerFormEmbedding b.toForm H.toForm c
            (τ.isotypic Z.inducing.coaction) (σ.isotypic X.compactAction),
            ∀ v, (e.map v : V) ∈ Z.realization.bottomLayerImage C.ambientPoints C.leviPoints

end CorrespondingLeviDatum

/-- In the full-parabolic case the normalized induction in degree zero is
the identity, the shift vanishes, and the two isotypic forms coincide. -/
def FullParabolicBottomLayerStatement (P : CartanPair A₀ g₀) : Prop :=
  ∀ (W : Type u) [AddCommGroup W] [Module ℂ W] (X : HarishChandraAction P W)
    (D : CompactWeightData P) (δ : CompactType A₀), D.IsLowest X.compactAction δ →
      ∃ Z : HarishChandraAction P W, Z = X ∧ (X.IsHermitian ↔ Z.IsHermitian) ∧
        D.IsLowest Z.compactAction δ ∧
        (∀ τ : CompactType A₀, τ.isotypic Z.compactAction = τ.isotypic X.compactAction) ∧
        ∀ H : X.InvariantHermitianForm, ∃ b : Z.InvariantHermitianForm, b.toForm = H.toForm

/-- The proper-parabolic clause of the bottom-layer theorem. -/
def ProperParabolicBottomLayerStatement (P : CartanPair A₀ g₀) : Prop :=
  ∀ (L : Type u) [CommRing L] [HopfAlgebra ℂ L]
      (W : Type u) [AddCommGroup W] [Module ℂ W] (X : HarishChandraAction P W)
      (D : CompactWeightData P) (Q : ProperThetaStableParabolic P L)
      (C : BottomLayerCartan D Q) (δ : CompactType A₀) (μ lambdaA : C.Weight),
      X.IsIrreducible → D.IsLowest X.compactAction δ → D.IsHighestWeight δ μ →
      C.IsLambdaA μ lambdaA → C.ContainsLambdaAParabolic lambdaA →
        ∃ Z : CorrespondingLeviDatum C X μ lambdaA,
          Z.HermiticityPreserved ∧ Z.HasBottomLayerSignatures ∧
          (∀ Z' : CorrespondingLeviDatum C X μ lambdaA, Nonempty (Z.inducing ≅ Z'.inducing)) ∧
          ∀ Y : GKModule.{u} P.pairCoordinates, Y.IsIrreducible →
            GKModule.IsSubquotient Y (Q.rightCohomologicalInduction Q.degree Z.inducing) →
            δ.Occurs Y.coaction → Nonempty (X.toGKModule ≅ Y)

/-- The statement of Theorem 2.3 for the algebraic Cartan pairs of the
paper. For a proper parabolic containing `𝔮ₐ`, the two irreducible
modules correspond through the prescribed lowest type, and Hermitian
forms compare on every dominant shifted type. The full parabolic is
the identity case. -/
def Theorem23Statement (P : CartanPair A₀ g₀) : Prop :=
  ProperParabolicBottomLayerStatement P ∧ FullParabolicBottomLayerStatement P

end ClassicalFPP
