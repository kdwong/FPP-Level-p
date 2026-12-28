import ClassicalFPP.SelectedConstituentInvariantMultiplicity

noncomputable section

open TauCeti TauCeti.Comodule ClassicalFPP.RationalComodule

namespace ClassicalFPP.Representations

universe u v w t

variable {A g : Type u} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation] {T : Type t} [AddCommGroup T] [Module ℂ T]
  [FiniteDimensional ℂ T] [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A)]
  (c : TauCeti.Comodule ℂ A T) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hA : AlgebraicPointsSeparate A) (X : Representations.{u} P)
  {W : Type v} [AddCommGroup W] [Module ℂ W] {Y : Type w} [AddCommGroup Y] [Module ℂ Y]

local notation "K" => fixedEnvelopingSubalgebra P.adjoint hP
local notation "M" => @Hom ℂ A T X.V _ _ _ _ _ _ c _ _ X.coaction
local notation:max "act" a:arg => fixedEnveloping_compactHomEnd c hP hA X a

/-- For an invariant subspace of a simple compact multiplicity space,
a nonzero equivariant map implies that the inclusion is surjective and
the map is injective. -/
theorem multiplicityMaps_bijective_of_invariant_cycle_quotient
    (E : FiniteCoalgebraDecomposition A)
    (hconn : ∀ e : A, e * e = e → e = 0 ∨ e = 1) (hX : X.IsIrreducible)
    (hfin : Module.Finite ℂ M)
    (hs : letI := c; ∀ S : Subcomodule ℂ A T, S = ⊥ ∨ S = ⊤)
    (o : K → Module.End ℂ W) (π : K → Module.End ℂ Y)
    (j : W →ₗ[ℂ] M) (hj : Function.Injective j)
    (q : W →ₗ[ℂ] Y) (qne : ∃ z, q z ≠ 0)
    (h₁ : ∀ a z, j (o a z) = act a (j z))
    (h₂ : ∀ a z, q (o a z) = π a (q z)) :
    Function.Surjective j ∧ Function.Injective q := by
  letI := c
  letI := X.coaction
  obtain ⟨z, hz⟩ := qne
  have orbit (w : W) (hw : w ≠ 0) (f : M) : ∃ a : K, j (o a w) = f := by
    have hw' : (j w).toLinearMap ≠ 0 := by
      intro h
      apply hw
      apply hj
      change j w = j 0
      rw [map_zero]
      exact Hom.ext fun t ↦ LinearMap.congr_fun h t
    obtain ⟨a, ha, hf⟩ :=
      X.exists_fixed_enveloping_of_prescribed_multiplicity c hP E hA hconn
        hX hfin hs (j w) f hw'
    exact ⟨⟨a, ha⟩, (h₁ _ _).trans (Hom.ext hf)⟩
  have hjs : Function.Surjective j := by
    intro f
    obtain ⟨a, ha⟩ := orbit z (fun h ↦ hz (h ▸ q.map_zero)) f
    exact ⟨o a z, ha⟩
  have hqi : Function.Injective q := by
    apply (injective_iff_map_eq_zero q).mpr
    intro w hw
    by_contra hw'
    obtain ⟨a, ha⟩ := orbit w hw' (j z)
    have he := hj ha
    exact hz (by rw [← he, h₂, hw, map_zero])
  exact ⟨hjs, hqi⟩

/-- An invariant subspace of the compact multiplicity space of an
irreducible joint module, with a nonzero invariant quotient, identifies
with the entire multiplicity space and with that quotient. -/
theorem multiplicityEquiv_of_invariant_cycle_quotient
    (E : FiniteCoalgebraDecomposition A)
    (hconn : ∀ e : A, e * e = e → e = 0 ∨ e = 1) (hX : X.IsIrreducible)
    (hfin : Module.Finite ℂ M)
    (hs : letI := c; ∀ S : Subcomodule ℂ A T, S = ⊥ ∨ S = ⊤)
    (o : K → Module.End ℂ W) (π : K → Module.End ℂ Y)
    (j : W →ₗ[ℂ] M) (hj : Function.Injective j)
    (q : W →ₗ[ℂ] Y) (hq : Function.Surjective q) (qne : ∃ z, q z ≠ 0)
    (h₁ : ∀ a z, j (o a z) = act a (j z))
    (h₂ : ∀ a z, q (o a z) = π a (q z)) :
    ∃ L : M ≃ₗ[ℂ] Y, ∀ a f, L (act a f) = π a (L f) := by
  obtain ⟨hjs, hqi⟩ := multiplicityMaps_bijective_of_invariant_cycle_quotient
    c hP hA X E hconn hX hfin hs o π j hj q qne h₁ h₂
  let J := LinearEquiv.ofBijective j ⟨hj, hjs⟩
  let Q := LinearEquiv.ofBijective q ⟨hqi, hq⟩
  refine ⟨J.symm.trans Q, ?_⟩
  intro a f
  obtain ⟨z, rfl⟩ := J.surjective f
  change q (J.symm (act a (j z))) = π a (q (J.symm (j z)))
  rw [← h₁]
  change q (J.symm (J (o a z))) = π a (q (J.symm (J z)))
  simp only [LinearEquiv.symm_apply_apply]
  exact h₂ a z

end ClassicalFPP.Representations
