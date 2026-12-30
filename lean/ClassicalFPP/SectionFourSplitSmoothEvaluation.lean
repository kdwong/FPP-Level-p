import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourSplitSmoothRealization
import ClassicalFPP.SectionFourProposition45Auxiliary

/-! Passage from compact evaluation to the action of the real parabolic tangent. -/

noncomputable section

open AlgebraicGeometry CategoryTheory LieAlgebra Representation WithConv
open ClassicalFPP.RationalComodule
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups Langlands.RealCoveringGroups
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 905000

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj originalCompactComponentsTopology
  originalCompactComponentsSmooth originalCompactComponentsCharted
  originalCompactComponentsLieGroup originalCompactComponentsT2

local notation "Base" => Spec (CommRingCat.of ℝ)
local notation "pt" => specOver ℝ ℝ
local notation "Chart" Q:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)

variable {n : ℕ} {c : Fin n → ℝ}

local notation "SpG" => symplecticGroupScheme ℝ n
local notation "KG" => originalSymplecticCompactScheme n
local notation "A" => compactSymplecticCoordinateAlgebra n
local notation "XK" => Spec (CommRingCat.of A)
local notation "Kᵣ" => (pt ⟶ (KG).X)
local notation "chartK" => 𝓘(ℝ, Fin (realPointsDimension XK) → ℝ)
local notation "C" => lemma47SplitCompactCoordinate c
local notation "Cᵣ" => WithConv (C →ₐ[ℝ] ℝ)
local notation "k₀" => realGroupHom (originalSymplecticCompactInclusion n)
local notation "i₀" => lemma47SplitCompactRealInclusion c
local notation "ε" => CompactRealPoints.pointHom A
local notation "ξ" => complexPointHom C
local notation "P₀" => originalSymplecticCartanPair n

open scoped SplitSmoothInstances

variable (F : SplitFlagSmoothScheme c)

local notation "PG" => (F.parabolic : Grp (Over Base))
local notation "p₀" => realGroupHom F.parabolic.arrow
local notation "j₀" => F.compactParabolicInclusion

private local instance : Smooth (PG).X.hom := F.parabolic_smooth
private local instance : IsAffine (PG).X.left := by
  let : IsClosedImmersion F.parabolic.arrow.hom.hom.left := F.parabolic_closed
  exact isAffine_of_isAffineHom F.parabolic.arrow.hom.hom.left


/-- The action on an induced module is determined by compact evaluation and the
operator induced by each real parabolic tangent on the coefficient space. -/
theorem SplitFlagSmoothScheme.equiv_of_inducing_action
    (X : Representations.{0} (P₀).pairCoordinates)
    {U : Type} [AddCommGroup U] [Module ℂ U]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    (ev : X.V →ₗ[ℂ] U) (ρ : Representation ℂ Cᵣ U) (B : F.RealParabolicLie → U → U)
    (hb : ∀ Y x, ev (X.action ((1 : ℂ) ⊗ₜ[ℝ] (F.parabolicRealLieEquiv Y).val) x) = B Y (ev x)) :
    let π : Representation ℂ Kᵣ X.V := (pointRepresentation X.coaction).comp ε
    let A₁ := complexificationLieEquiv (realSymplecticDefiningLieEquiv n)
    ∀ (e₀ : Representation.Equiv π (smoothLocallyFinitePart chartK (coind i₀ ρ)).toRepresentation)
      (_he₀ : ∀ x u, (e₀ x).val.val u = ev (π u x))
      (σ : Representation ℂ (pt ⟶ (PG).X) V)
      (hσ : ∀ p, Continuous (σ p : V → V))
      (_hσsmooth : ∀ v ∈ kFiniteVectors (σ.comp (j₀)),
        ContMDiff (Chart PG) 𝓘(ℝ, V) ∞ (fun p ↦ σ p v))
      (a : ρ.IntertwiningMap (σ.comp (j₀)))
      (_ha : Function.Injective a) (_hfin : ∀ w ∈ kFiniteVectors (σ.comp (j₀)), ∃ z, a z = w)
      (_hact : ∀ (Y : F.RealParabolicLie) (z : U),
        a (B Y z) = mvfderiv (Chart PG) (fun p ↦ σ p (a z)) 1 Y),
      let W := smoothCompactFiniteSections (IG := Chart SpG) p₀ k₀ σ
      ∃ E : Representation.Equiv π W.toRepresentation,
        (∀ x u, (E x).val.val (k₀ u) = a (ev (π u x))) ∧
        ∀ Y x, E (X.action (A₁ Y) x) =
          smoothCompactFiniteSectionsLieAction (I := Chart SpG) p₀ k₀ σ hσ Y (E x) := by
  intro π A₁ e₀ he₀ σ hσ hσsmooth a ha hfin hact W
  proof_checkpoint "split sections: obtaining compact identification"
  refine (F.exists_actualSmoothCompactEquiv_of_compact π ρ ev e₀ he₀ σ hσsmooth a ha hfin).elim
    fun E hE ↦ ?_
  have h₁ (x : X.V) : (E x).val.val 1 = a (ev x) := by
    have hx : π 1 x = x := congrArg (fun f : Module.End ℂ X.V ↦ f x) (map_one π)
    exact (congrArg (E x).val.val (map_one k₀).symm).trans
      ((hE x 1).trans (congrArg (fun y : X.V ↦ a (ev y)) hx))
  proof_checkpoint "split sections: using the parabolic tangent"
  refine ⟨E, hE, F.actualSmoothCompact_intertwines X σ hσ E.toIntertwiningMap ?_⟩
  intro Y x
  change (E (X.action ((1 : ℂ) ⊗ₜ[ℝ] (F.parabolicRealLieEquiv Y).val) x)).val.val 1 =
    mvfderiv (Chart PG) (fun p ↦ σ p ((E x).val.val 1)) 1 Y

  proof_checkpoint "split sections: composing evaluation"
  exact (h₁ _).trans ((congrArg a (hb Y x)).trans
    ((hact Y (ev x)).trans (congrArg (fun w : V ↦
      mvfderiv (Chart PG) (fun p ↦ σ p w) 1 Y) (h₁ x).symm)))

end ClassicalFPP.SectionFour
