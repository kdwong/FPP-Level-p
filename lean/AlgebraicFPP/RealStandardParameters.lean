import SharedGK.Modules.Basic
import AlgebraicFPP.RealBlockParameters
import AlgebraicFPP.DeterminantQuotient
import AlgebraicFPP.ReflectionCharacter

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups CategoryTheory
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 410000
set_option maxRecDepth 2600
namespace ClassicalFPP.SectionNine
open ABPTV
variable {K g : Type} [Group K] [LieRing g] [LieAlgebra ℂ g]
    {Q : HarishChandraPair K g}

open Rows

/-- Standard modules with the positive scalar character fixed. Both a
standard module and its determinant twist are allowed. The twist acts on
the inducing characters, not on the real exponents. -/
inductive SignedRealStandard (D : Multiset (ℕ × ℝ) → GK.{0} Q → Prop)
    (d : K →* ℂ) : Multiset (ℕ × ℝ) → GK.{0} Q → Prop where
  | original {p Y} : D p Y → SignedRealStandard D d p Y
  | sign {p Y} (h : D p Y) (χ : PairCharacter (standard Q))
      (hz : χ.differential = 0) (hd : ∀ k, Q.group.point k χ.value.val = d k) :
      SignedRealStandard D d (p.map determinantParameter) (GK.twisted χ Y)

/-- Uniqueness of the multiset of real Langlands parameters for an
irreducible quotient, including the choice of characters on the line
factors. The normalization fixes the action of the positive scalars. -/
def UniqueRealQuotients (D : Multiset (ℕ × ℝ) → GK.{0} Q → Prop)
    (d : K →* ℂ) : Prop :=
  ∀ {a₁ a₂ : Multiset (ℕ × ℝ)} {S T : GK.{0} Q},
    SignedRealStandard D d a₁ S → SignedRealStandard D d a₂ T →
    ∀ (Z : HC.{0} Q), Simple Z →
    ∀ (p : S ⟶ Z.obj) (q : T ⟶ Z.obj), Epi p → Epi q → a₁ = a₂

/-- For an irreducible quotient equivalent to its determinant twist,
the real line exponents of the two parities agree. -/
theorem UniqueRealQuotients.equal_lists
    {J l : Type} [Group J] [LieRing l] [LieAlgebra ℂ l] {P : HarishChandraPair J l}
    (C : ReflectionPair P Q) {D : Multiset (ℕ × ℝ) → GK.{0} Q → Prop}
    (hu : UniqueRealQuotients D C.cosets.det)
    {N : ℕ} {μ : Fin N → ℕ} {u : Fin (N - column μ 2) → ℝ}
    {S : GK.{0} Q} (hS : D (realBlockParameters μ u) S)
    {Z : HC.{0} Q} (hs : Simple Z) (p : S ⟶ Z.obj) (hp : Epi p)
    (T : Twisted C.cosets.det Z.obj.compactAction Z.obj.compactAction)
    (ht : ∀ x v, T.e (Z.obj.lieAction x v) = Z.obj.lieAction x (T.e v)) :
    residualExponents μ u 0 = residualExponents μ u 1 := by
  obtain ⟨χ,hχ,hk⟩ := C.sign_character
  obtain ⟨q,hq⟩ := determinant_quotient p hp C.cosets.det χ hχ hk T ht
  exact residual_lists_of_determinant μ u
    (hu (.original hS) (.sign hS χ hχ hk) Z hs p q hp hq)

end ClassicalFPP.SectionNine
