import ClassicalFPP.AlgebraicKnappStein
import Mathlib.Data.Set.Card

/-! The closed positive cones and compact comparisons for associated split flags. -/

noncomputable section

open CategoryTheory
set_option autoImplicit false

namespace ClassicalFPP.AlgebraicKnappSteinFamily

variable {A g Λ ι I : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation] {X : Λ → ι → Representations.{0} P}
  (d : ι → I → ℝ) (u : Λ → I → ℝ)

/-- Ordered pairs of signed axes whose relative order changes. -/
def crossings (a b : ι) : Set (I × I) :=
  {z | d a z.1 < d a z.2 ∧ d b z.2 < d b z.1}

/-- Nonnegative real parameter on every root crossed from a to b. -/
def InPositiveCone (v : Λ) (a b : ι) : Prop :=
  ∀ p q, d a p < d a q → d b q < d b p → u v p ≤ u v q

theorem inPositiveCone_self (v : Λ) (a : ι) : InPositiveCone d u v a a :=
  fun _ _ h h' ↦ (lt_asymm h h').elim

theorem inPositiveCone_trans
    (h : ∀ a b p q, d a p = d a q ↔ d b p = d b q)
    (v : Λ) (a b c : ι) (hab : InPositiveCone d u v a b)
    (hbc : InPositiveCone d u v b c) : InPositiveCone d u v a c := by
  intro p q ha hc
  rcases lt_trichotomy (d b p) (d b q) with hb | hb | hb
  · exact hbc p q hb hc
  · exact (ha.ne ((h b a p q).mp hb)).elim
  · exact hab p q ha hb

/-- Normalization can be checked on a collection of vectors determining
the intertwining maps. This permits several vectors at singular parameters. -/
def of_normalized_operators
    (h : ∀ a b p q, d a p = d a q ↔ d b p = d b q)
    (R : ∀ v a b, InPositiveCone d u v a b → (X v a ⟶ X v b))
    {J : Type} (z : ∀ v a, J → (X v a).V)
    (norm : ∀ v a b h j, Representations.linearMap (R v a b h) (z v a j) = z v b j)
    (det : ∀ v a b, InPositiveCone d u v a b →
      ∀ L M : X v a ⟶ X v b, (∀ j, Representations.linearMap L (z v a j) =
        Representations.linearMap M (z v a j)) → L = M) :
    AlgebraicKnappSteinFamily X where
  regular := InPositiveCone d u
  operator := R
  diagonal := inPositiveCone_self d u
  identity v a := det v a a (inPositiveCone_self d u v a) _ _ (norm v a a _)
  cocycle v a b c hab hbc hac := by
    apply det v a c (inPositiveCone_trans d u h v a b c hab hbc)
    intro j
    rw [norm, Representations.linearMap_comp, LinearMap.comp_apply, norm, norm]

/-- No flag in the given family splits the set of crossings into two
strictly smaller sets without introducing a new crossing. -/
def NoIntermediate (a b : ι) : Prop :=
  ¬ ∃ c, crossings d a c ⊂ crossings d a b ∧ crossings d c b ⊂ crossings d a b

variable (F : AlgebraicKnappSteinFamily X) {W : Type} [AddCommGroup W] [Module ℂ W]
    (ev : ∀ v a, (X v a).V →ₗ[ℂ] W)

/-- Commutativity on the compact realizations for one ordered pair. -/
def CompactComparison (a b : ι) : Prop :=
  ∀ v v' (h : F.regular v a b) (h' : F.regular v' a b),
    (∀ p q, d a p < d a q → d b q < d b p → u v q - u v p = u v' q - u v' p) →
    letI := (X v a).coaction
    letI := (X v' a).coaction
    letI := (X v b).coaction
    letI := (X v' b).coaction
    ∀ (j₁ : TauCeti.Comodule.Hom ℂ A (X v a).V (X v' a).V)
      (j₂ : TauCeti.Comodule.Hom ℂ A (X v b).V (X v' b).V),
      (∀ x, ev v' a (j₁ x) = ev v a x) → (∀ x, ev v' b (j₂ x) = ev v b x) →
      ∀ x, Representations.linearMap (F.operator v' a b h') (j₁ x) =
        j₂ (Representations.linearMap (F.operator v a b h) x)

/-- Compact invariance under changes of the uncrossed parameters follows by
induction on the number of inversions. No genericity is required. -/
theorem compactInvariant_of_intermediate [Finite I]
    (reg : ∀ v a b, F.regular v a b ↔ InPositiveCone d u v a b)
    (ident : ∀ v v' a, letI := (X v a).coaction; letI := (X v' a).coaction
      ∃ j : TauCeti.Comodule.Hom ℂ A (X v a).V (X v' a).V, ∀ x, ev v' a (j x) = ev v a x)
    (step : ∀ a b, NoIntermediate d a b → CompactComparison d u F ev a b) :
    F.CompactInvariantOfCrossedParameters d u ev := by
  suffices all : ∀ m, ∀ a b, (crossings d a b).ncard = m → CompactComparison d u F ev a b from
    fun v v' a b ↦ all _ a b rfl v v'
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro a b hab
    by_cases ht : NoIntermediate d a b
    · exact step a b ht
    obtain ⟨c, hl, hr⟩ := not_not.mp ht
    have left := ih _ ((Set.ncard_lt_ncard hl).trans_eq hab) a c rfl
    have right := ih _ ((Set.ncard_lt_ncard hr).trans_eq hab) c b rfl
    intro v v' h h' he j k hj hk x
    have sub {r s} (hsub : crossings d r s ⊆ crossings d a b)
        {z} (hz : F.regular z a b) : F.regular z r s := by
      apply (reg ..).mpr
      intro p q hp hq
      have h₀ := hsub (a := (p,q)) ⟨hp, hq⟩
      exact (reg ..).mp hz p q h₀.1 h₀.2
    have eq {r s} (hsub : crossings d r s ⊆ crossings d a b) :
        ∀ p q, d r p < d r q → d s q < d s p → u v q - u v p = u v' q - u v' p := by
      intro p q hp hq
      have h₀ := hsub (a := (p,q)) ⟨hp, hq⟩
      exact he p q h₀.1 h₀.2
    obtain ⟨i, hi⟩ := ident v v' c
    rw [F.cocycle v' a c b (sub hl.1 h') (sub hr.1 h') h',
      F.cocycle v a c b (sub hl.1 h) (sub hr.1 h) h,
      Representations.linearMap_comp, Representations.linearMap_comp, LinearMap.comp_apply,
      LinearMap.comp_apply, left v v' _ _ (eq hl.1) j i hj hi]
    exact right v v' _ _ (eq hr.1) i k hi hk _

end ClassicalFPP.AlgebraicKnappSteinFamily
