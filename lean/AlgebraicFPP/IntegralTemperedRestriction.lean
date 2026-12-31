import AlgebraicFPP.OrientedOrderedStandard
import AlgebraicFPP.RestrictedLongImage

/-! Proposition 6.4. The long operator on a selected tempered summand. -/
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

/-- The internal integral may be computed on the entire induction.
A fixed compact projection is absorbed into this integral. The Langlands
image and lowest type assertions are used on its summand alone. -/
theorem sorted_of_tempered_restriction (I : Finset (Fin R.f)) (D : SplitAxes N S E)
    (G : DefiningActions (R := R) K.complexPoints D.vector P) (U : CompactType A)
    (X Y : Ray → Representations.{0} P.pairCoordinates)
    (op : ∀ t, X t ⟶ Y t)
    (horder : ∀ t, SectionThree.GenericOrder ((RAY I) t) (X t))
    (M : Ray → Representations.{0} P.pairCoordinates)
    (i : ∀ t, M t ⟶ X t) (q : ∀ t, X t ⟶ M t)
    (hret : ∀ t, i t ≫ q t = 𝟙 (M t))
    (hirr : ∀ t, (intertwinerImage (i t ≫ op t)).IsIrreducible)
    (ho : ∀ t, U.Occurs (intertwinerImage (i t ≫ op t)).coaction)
    {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (η : Representation ℂ K.K V) (ω : Representation ℂ K.K W)
    (p : ∀ t, (π₀ I).Equiv (compactAt K.complexPoints (X t)))
    (b : ∀ t, (compactAt K.complexPoints (Y t)).Equiv ω)
    (E₀ : (π₀ I).IntertwiningMap (π₀ I))
    (hE : ∀ t v, linearMap (q t ≫ i t) (p t v) = p t (E₀ v))
    (B₀ : Ray → (π₀ I).IntertwiningMap η) (C₀ : Ray → η.IntertwiningMap ω)
    (ha : ∀ t, (b t).toIntertwiningMap.comp
        ((restrictMorphism K.complexPoints (op t)).comp (p t).toIntertwiningMap) =
        (C₀ t).comp (B₀ t))
    (F : R.CentralIntegral I (fun t ↦ (B₀ t).toLinearMap))
    (L : ∀ t, StandardIntertwinerFactorization.{0} (C₀ t))
    (hdim : ∀ τ : CompactType A, FiniteDimensional ℂ ((σ₀ τ).IntertwiningMap (π₀ I)) ∧
      FiniteDimensional ℂ ((σ₀ τ).IntertwiningMap η) ∧
      FiniteDimensional ℂ ((σ₀ τ).IntertwiningMap ω))
    (hf : ∀ (T : R.Column I) (τ : CompactType A),
      Occurs (V := ↥(T.target K.complexPoints G).toSubmodule)
        (σ₀ τ) (T.target K.complexPoints G).toRepresentation →
      ∀ t, letI := (L t).space_add; letI := (L t).space_module
        ∀ j, R.MovingFactors I G.large (G.small.comp K.complexPoints) (σ₀ τ) t.val
          (IntertwiningMap.llcomp (σ₀ τ) _ _ ((L t).factor j))) :
    HasSortedProduct N Z S E K I D G U := by
  have him (t) := projected_long_retains K.linearlyReductive U (i t) (q t) (hret t)
    (op t) (hirr t) (ho t)
  refine sorted_of_standard N Z S E K I D G U X Y (fun t ↦ (q t ≫ i t) ≫ op t)
    horder (fun t ↦ (him t).1) (fun t ↦ (him t).2) η ω p b
    (fun t ↦ (B₀ t).comp E₀) C₀ ?_ (F.transform E₀.toLinearMap LinearMap.id) L hdim hf
  intro t
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  change b t (linearMap (op t) (linearMap (q t ≫ i t) (p t v))) = C₀ t (B₀ t (E₀ v))
  rw [hE]
  exact LinearMap.congr_fun (congrArg IntertwiningMap.toLinearMap (ha t)) (E₀ v)

#print axioms sorted_of_tempered_restriction
end IntegralDatum
end ClassicalFPP.SectionSix
