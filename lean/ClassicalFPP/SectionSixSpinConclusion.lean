import ClassicalFPP.SectionSixSpinDescent
import AlgebraicFPP.HCRealization

/-! The first noncompact level of a nongenuine spin module. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.HarishChandra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open ABPTV RationalComodule

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} (p : ABPTV.Inflation A B)
  (R : P.pairCoordinates.Presentation) (S : (p.upstairs P).pairCoordinates.Presentation)

/-- A form invariant under the covering group is invariant under the
quotient if every real point of the quotient has a real lift. -/
theorem form_down
    (hsurj : ∀ k : A →ₐ[ℝ] ℝ, ∃ q : B →ₐ[ℝ] ℝ, q.comp p.pull.toAlgHom = k)
    (Y : HC.{0} R.pair) (H : InvariantHermitianForm S (p.inflate R S Y)) :
    ∃ F : InvariantHermitianForm R Y, F.toForm = H.toForm := by
  refine ⟨⟨H.toForm,H.property.1,?_,H.property.2.2⟩,rfl⟩
  intro k v w
  obtain ⟨q,rfl⟩ := hsurj k
  rw [← p.real_action R S Y q, ← p.real_action R S Y q]
  exact H.property.2.1 q v w

/-- The first-level conclusion for the descended form implies the
same conclusion upstairs, with its original normalization. -/
theorem indefinite_of_inflated_form (D : CompactWeightData P)
    (Y : HC.{0} R.pair) (H : InvariantHermitianForm S (p.inflate R S Y))
    (hH : H.Nondegenerate) (hf : ∃ F : InvariantHermitianForm R Y, F.toForm = H.toForm)
    (h : ∀ F : InvariantHermitianForm R Y, F.Nondegenerate →
      IndefiniteOn F.toForm (ABPTV.firstLevel R D Y)) :
    IndefiniteOn H.toForm (ABPTV.firstLevel S (p.weights D) (p.inflate R S Y)) := by
  obtain ⟨F,he⟩ := hf
  apply (p.indefinite_iff R S Y D H.toForm).mpr
  rw [← he]
  apply h F
  change F.toForm.Nondegenerate
  rw [he]
  exact hH

/-- Reduction to the orthogonal group in the presence of real lifts.
Only the implication from a weakly good realization downstairs to
one upstairs is needed. -/
theorem nongenuine_spin_conclusion [IsKilling ℂ (ℂ ⊗[ℝ] g)]
    (hq : QuotientCoordinates p.pullℂ)
    (hsurj : ∀ k : A →ₐ[ℝ] ℝ, ∃ q : B →ₐ[ℝ] ℝ, q.comp p.pull.toAlgHom = k)
    (hlift : ∀ Y : HC.{0} R.pair, Simple Y → HasProperWeaklyGoodRangeRealization R Y →
      HasProperWeaklyGoodRangeRealization S (p.inflate R S Y))
    (D : CompactWeightData P) (X : HC.{0} S.pair)
    (hk : ∀ k : WithConv ((ℂ ⊗[ℝ] B) →ₐ[ℂ] ℂ),
      WithConv.toConv (k.ofConv.comp p.pullℂ.toAlgHom) = 1 →
      ∀ v, atPoint k.ofConv (inCoordinates S X).coaction v = v)
    (hi : Simple X) (H : InvariantHermitianForm S X) (hH : H.Nondegenerate)
    (hno : ¬ HasProperWeaklyGoodRangeRealization S X)
    (horth : ∀ Y : HC.{0} R.pair, p.inflate R S Y = X →
      Simple Y → (¬ HasProperWeaklyGoodRangeRealization R Y) →
      ∀ F : InvariantHermitianForm R Y, F.Nondegenerate →
        IndefiniteOn F.toForm (ABPTV.firstLevel R D Y)) :
    IndefiniteOn H.toForm (ABPTV.firstLevel S (p.weights D) X) := by
  obtain ⟨Y,rfl⟩ := nongenuine_descends p R S X hq hk
  have hs := (p.simple R S Y).mp hi
  exact indefinite_of_inflated_form p R S D Y H hH (form_down p R S hsurj Y H)
    (horth Y rfl hs (fun h ↦ hno (hlift Y hs h)))

end ClassicalFPP.SectionSix
