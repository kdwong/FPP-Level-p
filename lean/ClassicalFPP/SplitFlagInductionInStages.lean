import ClassicalFPP.SplitFlagKnappSteinComposition

/-! Composition of intertwiners induced from a common coarser Levi. -/

noncomputable section
open CategoryTheory
set_option autoImplicit false

namespace ClassicalFPP.AlgebraicKnappSteinFamily

variable {A B g l Λ ι I : Type} [CommRing A] [HopfAlgebra ℂ A]
    [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [LieRing l] [LieAlgebra ℂ l] {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
    {X : Λ → ι → Representations.{0} P}
    (d : ι → I → ℝ) (u : Λ → I → ℝ) (F : AlgebraicKnappSteinFamily X)
    (v : Λ) (G : Representations.{0} L ⥤ Representations.{0} P)

/-- The stated comparison is induced from an intertwiner on the common Levi. -/
def InducedComparison (a b : ι) (h : F.regular v a b)
    {U V : Representations.{0} L} (e : X v a ≅ G.obj U) (f : X v b ≅ G.obj V) : Prop :=
  ∃ T : U ⟶ V, F.operator v a b h ≫ f.hom = e.hom ≫ G.map T

/-- For a fixed parameter and outer induction, comparison in stages
extends to every regular composite. At the endpoints the two inducing
isomorphisms can be prescribed independently. This includes singular
parameters and arbitrary multiplicities of the inducing representation. -/
theorem inducedComparison_of_steps [Finite I]
    (reg : ∀ a b, F.regular v a b ↔ InPositiveCone d u v a b)
    (E : ∀ a, ∀ U : Representations.{0} L, (X v a ≅ G.obj U) → Prop)
    (existsIso : ∀ a, ∃ U e, E a U e)
    (step : ∀ a b, NoIntermediate d a b → ∀ h : F.regular v a b,
      ∀ U V e f, E a U e → E b V f → F.InducedComparison v G a b h e f) :
    ∀ a b (h : F.regular v a b) U V e f,
      E a U e → E b V f → F.InducedComparison v G a b h e f := by
  suffices aux : ∀ m, ∀ a b, (crossings d a b).ncard = m →
      ∀ (h : F.regular v a b) U V e f,
        E a U e → E b V f → F.InducedComparison v G a b h e f from
    fun a b ↦ aux _ a b rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro a b hab h U V e f he hf
    by_cases hs : NoIntermediate d a b
    · exact step a b hs h U V e f he hf
    obtain ⟨c, hc, hc'⟩ := not_not.mp hs
    obtain ⟨W, j, hj⟩ := existsIso c
    have sub {r s} (hsub : crossings d r s ⊆ crossings d a b) : F.regular v r s := by
      apply (reg r s).mpr
      intro p q hp hq
      have h₀ := hsub (a := (p,q)) ⟨hp,hq⟩
      exact (reg a b).mp h p q h₀.1 h₀.2
    obtain ⟨T, ht⟩ := ih _ ((Set.ncard_lt_ncard hc).trans_eq hab) a c rfl
      (sub hc.1) U W e j he hj
    obtain ⟨S, hs'⟩ := ih _ ((Set.ncard_lt_ncard hc').trans_eq hab) c b rfl
      (sub hc'.1) W V j f hj hf
    refine ⟨T ≫ S, ?_⟩
    rw [F.cocycle v a c b (sub hc.1) (sub hc'.1) h, Category.assoc,
      hs', ← Category.assoc, ht, Category.assoc, G.map_comp]

end ClassicalFPP.AlgebraicKnappSteinFamily
