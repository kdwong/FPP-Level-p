import ClassicalFPP.SectionSixOrdinaryAction
import ClassicalFPP.OrdinaryCompactLeviRestriction
import ClassicalFPP.SectionSevenRank

/-! Evaluation on a one-dimensional inducing module for a normalized
ordinary principal series. The character formula follows from equivariance
at each point of the compact subgroup of the Levi. -/


noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped ComplexConjugate
open OrdinaryInduction LieAlgebra SectionFour
set_option quotPrecheck false
variable {A B g₀ l K : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [LieRing l] [LieAlgebra ℂ l] [Group K]
  {P : CartanPair A g₀} [P.pairCoordinates.Presentation] {M : GKCoordinates B l} [M.Presentation]
  (N : NormalizedData P.pairCoordinates M) (Z : Representations.{0} M)
  (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "p" => N.parabolicData.parabolic
local notation "ind" χ:max => ((N.parameterFunctor χ P.preservesBracket).obj Z)
local notation "evalχ" χ:max => (N.parameterEvaluation P.preservesBracket χ Z)

local notation "r₀" => N.parabolicData.compact.coordinate

theorem scalar_at_origin
    (χ : ℂ → PairCharacter N.parabolicData.parabolicPair)
    (hc : ((χ (origin.val : ℂ)).value : B) = 1) (hP : P.AdjointDefinedOverReal)
    (C : CompactAction κ (P.pairCoordinatesConjugation hP) (ordinaryRay N Z χ))
    (F : C.F ≃ₗ[ℂ] Z.V)
    (hF : ∀ x, F (C.ev x) = (evalχ (χ (origin.val : ℂ))) (C.E origin x))
    (k : K) (b : B →ₐ[ℂ] ℂ) (z : ℂ)
    (hb : (κ k).ofConv = b.comp (r₀).toAlgHom)
    (hz : ∀ v, atPoint b Z.coaction v = z • v)
    (u : (ordinaryRay N Z χ origin).V) :
    C.ev (compactAt κ (ordinaryRay N Z χ origin) k u) = z • C.ev u := by
  have hE : C.E origin (compactAt κ (ordinaryRay N Z χ origin) k u) =
      compactAt κ (ordinaryRay N Z χ origin) k (C.E origin u) :=
    (C.E origin).toIntertwiningMap.isIntertwining _ _ k u
  apply F.injective
  rw [hF,hE,map_smul,hF]
  have h := (N.parameterEvaluation_atPoint P.preservesBracket (χ (origin.val : ℂ))
    Z hc b (C.E origin u)).symm
  rw [← hb,hz] at h
  exact h

theorem ordinary_scalar_action
    (hP : P.AdjointDefinedOverReal)
    (hκ : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (hspan : (p).toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hinter : ∀ x : p, x.val ∈ P.k → x ∈ N.parabolicData.parabolicPair.inclusion.range)
    (χ : ℂ → PairCharacter N.parabolicData.parabolicPair)
    (hc : ∀ t : ℂ, ((χ t).value : B) = 1)
    (ζ : Module.Dual ℂ 𝔤) (hr : ∀ x, ζ (complexificationConjugation g₀ x) = conj (ζ x))
    (hk : ∀ x : P.k, ζ x.val = 0)
    (hχ : ∀ (t : ℂ) (x : p), (χ t).differential x - (χ 0).differential x = t * ζ x.val)
    (f : Module.Dual ℂ Z.V) (hf : Function.Injective f) :
    ∃ C : CompactAction κ (P.pairCoordinatesConjugation hP) (ordinaryRay N Z χ),
      C.ζ = ζ ∧ (∃ l₀ : Module.Dual ℂ C.F, Function.Injective l₀) ∧
      ∀ (k : K) (b : B →ₐ[ℂ] ℂ) (z : ℂ), (κ k).ofConv = b.comp (r₀).toAlgHom →
        (∀ v, atPoint b Z.coaction v = z • v) →
        ∀ u, C.ev (compactAt κ (ordinaryRay N Z χ origin) k u) = z • C.ev u := by
  obtain ⟨C,hζ,F,hF⟩ := ordinary_compact_action N Z κ hP hκ hspan hinter χ hc ζ hr hk hχ
  exact ⟨C,hζ,⟨f.comp F.toLinearMap,hf.comp F.injective⟩,
    scalar_at_origin N Z κ χ (hc _) hP C F (hF origin)⟩

end ClassicalFPP.SectionSeven
