import SharedGK.Modules.Basic
import AlgebraicFPP.OrientedCentralMultiplicity
import AlgebraicFPP.OrientedFactorization
import AlgebraicFPP.OrientedChangeOfOrder

noncomputable section
open Langlands.HarishChandra
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 480000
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

/-- Suppose that in the chosen order the long intertwiner is the product
of the integral on the internal roots and a standard operator on the
complementary roots. It suffices to check the individual simple factors
on the compact types occurring in the indicated columns. -/
theorem sorted_of_standard (I : Finset (Fin R.f)) (D : SplitAxes N S E)
    (G : DefiningActions (R := R) K.complexPoints D.vector P) (U : CompactType A)
    (X Y : Ray → Representations.{0} P.pairCoordinates)
    (op : ∀ t, X t ⟶ Y t)
    (horder : ∀ t, SectionThree.GenericOrder ((RAY I) t) (X t))
    (hirr : ∀ t, (intertwinerImage (op t)).IsIrreducible)
    (hn : ∀ t, letI := U.action
               letI := (X t).coaction
               ∃ (j : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A) (Fin U.dim → ℂ) (X t).V)
                 (v : Fin U.dim → ℂ), linearMap (op t) (j v) ≠ 0)
    {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (η : Representation ℂ K.K V) (ω : Representation ℂ K.K W)
    (p : ∀ t, (π₀ I).Equiv (compactAt K.complexPoints (X t)))
    (b : ∀ t, (compactAt K.complexPoints (Y t)).Equiv ω)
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
  refine ⟨X, Y, op, horder, hirr, hn, W, inferInstance, inferInstance, ω, p, b, ?_⟩
  intro T τ ho
  letI : Nontrivial (Fin τ.dim → ℂ) := τ.simple.1
  obtain ⟨x, hx⟩ := exists_ne (0 : Fin τ.dim → ℂ)
  have hε : SeparatingPointFamily fun k ↦ (K.complexPoints k).ofConv := K.separating
  letI : IsIrreducible (σ₀ τ) := restriction_irreducible K.complexPoints hε τ.action τ.simple
  obtain ⟨h₁,h₂,h₃⟩ := hdim τ
  exact ⟨OrderedColumnFactors.of_standard (σ₀ τ) B₀ C₀ ha
    (CentralIntegral.on_column (σ₀ τ) (π₀ I) x hx F) L (hf T τ ho)⟩

end IntegralDatum
end ClassicalFPP.SectionSix
