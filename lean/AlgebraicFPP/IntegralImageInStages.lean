import AlgebraicFPP.TemperedCompactProjection
import AlgebraicFPP.IntegralTemperedRestriction
import AlgebraicFPP.OrientedSortedStandard

/-! Proposition 6.4 for an ordinary family induced in stages. -/
noncomputable section
open Langlands.HarishChandra
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped ComplexConjugate
open OrdinaryInduction LieAlgebra Module
set_option quotPrecheck false
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "o" => (⟨0, Set.mem_Ici.mpr (le_refl (0 : ℝ))⟩ : Ray)
variable {A B g₀ l : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [LieRing l] [LieAlgebra ℂ l]
  {P : CartanPair A g₀} [ρP : P.pairCoordinates.Presentation] {M : GKCoordinates B l} [M.Presentation]
  (N : NormalizedData P.pairCoordinates M) (Z : Representations.{0} M)

variable {a : Type} [AddCommGroup a] [Module ℂ a] (S : SplitData N a)

open ABPTV SectionFour

namespace IntegralDatum

variable {R : IntegralDatum} {I : Finset (Fin R.f)}
    (E : R.SplitCoordinates a) (K : CompactRealization A)


open CategoryTheory Representations

local notation "RAY" I:arg => ordinaryRay N Z
  (splitLine N S (R.parameterAt E R.x) (R.lineDirection E I))

open SectionThree

local notation "π₀" I:arg => compactAt K.complexPoints ((RAY I) o)
local notation "σ₀" τ:arg => typeAt K.complexPoints τ

open SectionSeven

/-- The projection is constructed from the tempered induction at the
initial parameter. In particular no projected image, projectors or
choices of summand along the ray occur in the hypotheses. -/
theorem sorted_of_induction_in_stages (I : Finset (Fin R.f)) (D : SplitAxes N S E)
    (G : DefiningActions (R := R) K.complexPoints D.vector P) (U : CompactType A)
    (X Y : Ray → Representations.{0} P.pairCoordinates)
    (op : ∀ t, X t ⟶ Y t)
    (horder : ∀ t, SectionThree.GenericOrder ((RAY I) t) (X t))
    {H : Type} [AddCommGroup H] [Module ℂ H]
    (ev : ∀ t, (X t).V →ₗ[ℂ] H)
    (N₁ : TemperedStage (P := P) X ev)
    (hsep : ∀ t, SectionFive.CompactEvaluationDetermines (X t) (ev t))
    (D₁ : CompactWeightData P) (hlow : D₁.IsLowest (X o).coaction U)
    (hlang : ∀ (T : Representations.{0} N₁.M) (i : T ⟶ N₁.Z) (q : N₁.Z ⟶ T),
      T.IsIrreducible → i ≫ q = 𝟙 T → D₁.IsLowest ((N₁.inductionAt o).obj T).coaction U →
        ∀ t, SectionThree.PositiveLanglandsImage D₁ (N₁.inclusion i t ≫ op t))
    {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (η : Representation ℂ K.K V) (ω : Representation ℂ K.K W)
    (p : ∀ t, (π₀ I).Equiv (compactAt K.complexPoints (X t)))
    (b : ∀ t, (compactAt K.complexPoints (Y t)).Equiv ω)
    (hp : ∀ t v, ev o (p o v) = ev t (p t v))
    (B₀ : Ray → (π₀ I).IntertwiningMap η) (C₀ : Ray → η.IntertwiningMap ω)
    (ha : ∀ t, (b t).toIntertwiningMap.comp
        ((restrictMorphism K.complexPoints (op t)).comp (p t).toIntertwiningMap) =
        (C₀ t).comp (B₀ t))
    (F : R.CentralIntegral I (fun t ↦ (B₀ t).toLinearMap))
    (Lstd : ∀ t, StandardIntertwinerFactorization.{0} (C₀ t))
    (hdim : ∀ τ : CompactType A, FiniteDimensional ℂ ((σ₀ τ).IntertwiningMap (π₀ I)) ∧
      FiniteDimensional ℂ ((σ₀ τ).IntertwiningMap η) ∧
      FiniteDimensional ℂ ((σ₀ τ).IntertwiningMap ω))
    (hf : ∀ (T : R.Column I) (τ : CompactType A),
      Occurs (V := ↥(T.target K.complexPoints G).toSubmodule)
        (σ₀ τ) (T.target K.complexPoints G).toRepresentation →
      ∀ t, letI := (Lstd t).space_add; letI := (Lstd t).space_module
        ∀ j, R.MovingFactors I G.large (G.small.comp K.complexPoints) (σ₀ τ) t.val
          (IntertwiningMap.llcomp (σ₀ τ) _ _ ((Lstd t).factor j))) :
    HasSortedProduct N Z S E K I D G U := by
  obtain ⟨T,i,q,L,hs,hq,hl,hL⟩ :=
    N₁.select_on_ray K.complexPoints K.separating p hsep hp hlow
  have hpos := hlang T i q hs hq (hl o)
  exact sorted_of_tempered_restriction N Z S E K I D G U X Y op horder
    (fun t ↦ (N₁.inductionAt t).obj T) (N₁.inclusion i) (N₁.projection q)
    (N₁.split i q hq) (fun t ↦ (hpos t).irreducible)
    (fun t ↦ (hpos t).retainsLowest U (hl t)) η ω p b L hL B₀ C₀ ha F Lstd hdim hf

#print axioms sorted_of_induction_in_stages
end IntegralDatum
end ClassicalFPP.SectionSix
