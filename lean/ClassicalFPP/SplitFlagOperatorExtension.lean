import ClassicalFPP.SplitFlagKnappSteinComposition

/-! Extension of elementary normalized maps on a finite set of signed axes. -/

noncomputable section
open CategoryTheory
set_option autoImplicit false

namespace ClassicalFPP.AlgebraicKnappSteinFamily

variable {A g Λ ι I J : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates A g} [P.Presentation] {X : Λ → ι → Representations.{0} P}
    (d : ι → I → ℝ) (u : Λ → I → ℝ) [Finite I]
    (z : ∀ v a, J → (X v a).V)

/-- A normalized map between the endpoints is obtained by composing
maps for pairs admitting no intermediate flag with fewer inversions. -/
theorem normalized_map_of_steps
    (step : ∀ v a b, NoIntermediate d a b → InPositiveCone d u v a b →
      ∃ f : X v a ⟶ X v b, ∀ j, Representations.linearMap f (z v a j) = z v b j)
    (v : Λ) (a b : ι) (h : InPositiveCone d u v a b) :
    ∃ f : X v a ⟶ X v b, ∀ j, Representations.linearMap f (z v a j) = z v b j := by
  generalize hn : (crossings d a b).ncard = n
  induction n using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    by_cases he : NoIntermediate d a b
    · exact step v a b he h
    obtain ⟨c, hl, hr⟩ := not_not.mp he
    have sub {r s} (hs : crossings d r s ⊆ crossings d a b) : InPositiveCone d u v r s := by
      intro p q hp hq
      have hpq := hs (a := (p, q)) ⟨hp, hq⟩
      exact h p q hpq.1 hpq.2
    obtain ⟨f, hf⟩ := ih _ ((Set.ncard_lt_ncard hl).trans_eq hn) a c (sub hl.1) rfl
    obtain ⟨g, hg⟩ := ih _ ((Set.ncard_lt_ncard hr).trans_eq hn) c b (sub hr.1) rfl
    exact ⟨f ≫ g, fun j ↦ (congrArg (Representations.linearMap g) (hf j)).trans (hg j)⟩

/-- If the prescribed vectors distinguish intertwining maps on each
forward pair, then the construction is independent of the chain. The
extension has precisely the required closed positive region. -/
theorem normalized_family_of_steps
    (h : ∀ a b p q, d a p = d a q ↔ d b p = d b q)
    (step : ∀ v a b, NoIntermediate d a b → InPositiveCone d u v a b →
      ∃ f : X v a ⟶ X v b, ∀ j, Representations.linearMap f (z v a j) = z v b j)
    (det : ∀ v a b, InPositiveCone d u v a b →
      ∀ L M : X v a ⟶ X v b, (∀ j, Representations.linearMap L (z v a j) =
        Representations.linearMap M (z v a j)) → L = M) :
    ∃ F : AlgebraicKnappSteinFamily X,
      (∀ v a b c, F.regular v a b → F.regular v b c → F.regular v a c) ∧
      (∀ v a b, F.regular v a b ↔ InPositiveCone d u v a b) ∧
      (∀ v a b h j, Representations.linearMap (F.operator v a b h) (z v a j) = z v b j) ∧
      (∀ v a b h (f : X v a ⟶ X v b),
        (∀ j, Representations.linearMap f (z v a j) = z v b j) → F.operator v a b h = f) := by
  choose R hR using normalized_map_of_steps d u z step
  refine ⟨of_normalized_operators d u h R z hR det, inPositiveCone_trans d u h,
    fun _ _ _ ↦ Iff.rfl, hR, ?_⟩
  exact fun v a b hab f hf ↦ det v a b hab (R v a b hab) f
    (fun j ↦ (hR v a b hab j).trans (hf j).symm)

end ClassicalFPP.AlgebraicKnappSteinFamily
