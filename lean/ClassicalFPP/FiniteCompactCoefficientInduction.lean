import ClassicalFPP.CompactFiniteHom
import ClassicalFPP.HarishChandraSubquotients
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section

open CategoryTheory ClassicalFPP.RationalComodule TauCeti.Comodule

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.Representations

universe u

variable {A g : Type u} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation]

local notation "Simp" => fun (T : Representations P) ↦
  let _ := T.coaction
  ∀ S : TauCeti.Subcomodule ℂ A T.V, S = ⊥ ∨ S = ⊤

set_option maxHeartbeats 2000000 in
/-- Induction on the dimension of a compact subrepresentation, using a
simple subquotient decomposition and the inclusion of each constituent
in the original module. -/
theorem finite_compact_coefficient_induction
    (hfull : Function.Surjective P.inclusion) (hred : IsLinearlyReductive.{u} A)
    (X : Representations.{u} P) (M : Representations.{u} P → Prop)
    (hzero : ∀ T : Representations.{u} P, Subsingleton T.V → M T)
    (hsimple : ∀ (T : Representations.{u} P) [FiniteDimensional ℂ T.V],
      Nontrivial T.V → Simp T → ∀ (i : T ⟶ X), Function.Injective (linearMap i) → M T)
    (hext : ∀ (T : Representations.{u} P) (S : T.StableSubmodule),
      M S.asGK → M S.quotientGK → M T)
    (T : Representations.{u} P) [FiniteDimensional ℂ T.V]
    (i : T ⟶ X) (hi : Function.Injective (linearMap i)) : M T := by
  classical
  have aux : ∀ (m : ℕ) (V : Representations.{u} P) [FiniteDimensional ℂ V.V],
      Module.finrank ℂ V.V = m → ∀ (f : V ⟶ X), Function.Injective (linearMap f) → M V := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro V _ hm f hf
      by_cases hnt : Nontrivial V.V
      · let _ := V.coaction
        by_cases hs : Simp V
        · exact hsimple V hnt hs f hf
        · change ¬∀ S : TauCeti.Subcomodule ℂ A V.V, S = ⊥ ∨ S = ⊤ at hs
          push Not at hs
          obtain ⟨S, hS₀, hS₁⟩ := hs
          let W := stableSubmoduleOfFullCompact hfull S
          let L := W.asGK
          let R := W.quotientGK
          let j : L ⟶ V := ofMap W.inclusion W.inclusion_intertwines
          let _ := R.coaction
          let q : Hom ℂ A V.V R.V := toComoduleHom W.projection_intertwines
          let _ : FiniteDimensional ℂ L.V := inferInstanceAs (FiniteDimensional ℂ S.toSubmodule)
          let _ : FiniteDimensional ℂ R.V :=
            inferInstanceAs (FiniteDimensional ℂ (V.V ⧸ S.toSubmodule))

          obtain ⟨s, hsec⟩ := hred V.V R.V q S.toSubmodule.mkQ_surjective
          let k : R ⟶ V := ofMap s.toLinearMap (intertwines_of_full_compact hfull _ s.map_coact)
          have hk : Function.Injective (linearMap k) :=
            (show Function.RightInverse s q from hsec).injective
          have hltL : Module.finrank ℂ L.V < m := by
            rw [← hm]
            have hproper : S.toSubmodule < ⊤ :=
              lt_of_le_of_ne le_top (fun e ↦ hS₁ (TauCeti.Subcomodule.toSubmodule_eq_top.mp e))
            change Module.finrank ℂ S.toSubmodule < Module.finrank ℂ V.V
            simpa only [finrank_top] using Submodule.finrank_lt_finrank_of_lt hproper
          have hltR : Module.finrank ℂ R.V < m := by
            have hnonzero : S.toSubmodule ≠ ⊥ :=
              fun e ↦ hS₀ (TauCeti.Subcomodule.toSubmodule_eq_bot.mp e)
            have : Nontrivial S.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr hnonzero
            have hp : 0 < Module.finrank ℂ S.toSubmodule := Module.finrank_pos
            have hsum := S.toSubmodule.finrank_quotient_add_finrank
            change Module.finrank ℂ R.V + Module.finrank ℂ S.toSubmodule = _ at hsum
            omega
          refine hext V W (ih _ hltL L rfl (j ≫ f) ?_) (ih _ hltR R rfl (k ≫ f) ?_)
          · exact hf.comp Subtype.val_injective
          · exact hf.comp hk
      · exact hzero V (not_nontrivial_iff_subsingleton.mp hnt)
  exact aux _ T rfl i hi

end ClassicalFPP.Representations
