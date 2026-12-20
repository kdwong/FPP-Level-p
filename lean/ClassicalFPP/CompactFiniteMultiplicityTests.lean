import ClassicalFPP.CompactFiniteMultiplicityCuts
import ClassicalFPP.RationalComoduleProduct
import ClassicalFPP.RationalComoduleExact
import ClassicalFPP.WeaklyGoodRealization
import Mathlib.RingTheory.Finiteness.Prod

noncomputable section

open WithConv TauCeti.Comodule TauCeti.Subcomodule

namespace ClassicalFPP.RationalComodule

universe u

variable {C V : Type u} [CommRing C] [HopfAlgebra ℂ C] [AddCommGroup V] [Module ℂ V]
  (c : TauCeti.Comodule ℂ C V)
  (h : ∀ (n : ℕ) (d : TauCeti.Comodule ℂ C (Fin n → ℂ)), letI := d; letI := c
    (Nontrivial (Fin n → ℂ) ∧ ∀ S : TauCeti.Subcomodule ℂ C (Fin n → ℂ), S = ⊥ ∨ S = ⊤) →
      Module.Finite ℂ (Hom ℂ C (Fin n → ℂ) V))

include h in
set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
private theorem finite_hom_of_simple_source
    {T : Type u} [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T] [Nontrivial T]
    (e : TauCeti.Comodule ℂ C T)
    (hs : letI := e; ∀ S : TauCeti.Subcomodule ℂ C T, S = ⊥ ∨ S = ⊤) :
    letI := e; letI := c; Module.Finite ℂ (Hom ℂ C T V) := by
  let _ := e
  let _ := c
  let n := Module.finrank ℂ T
  let E : (Fin n → ℂ) ≃ₗ[ℂ] T := (Module.finBasis ℂ T).equivFun.symm
  let d := transport e E
  let _ := d
  let f := transportHom e E
  let _ : Nontrivial (Fin n → ℂ) := E.toEquiv.nontrivial
  have hs' (S : TauCeti.Subcomodule ℂ C (Fin n → ℂ)) : S = ⊥ ∨ S = ⊤ := by
    rcases hs (S.map f) with hb | ht
    · left
      apply le_antisymm ?_ bot_le
      intro t ht
      have he := mem_map_of_mem f ht
      rw [hb, mem_bot] at he
      exact mem_bot.mpr (E.injective (he.trans (E.map_zero).symm))
    · right
      apply le_antisymm le_top ?_
      intro t _
      have he : f t ∈ S.map f := ht ▸ mem_top (f t)
      obtain ⟨t', ht', he'⟩ := mem_map.mp he
      exact E.injective he' ▸ ht'
  let _ : Module.Finite ℂ (Hom ℂ C (Fin n → ℂ) V) := h n d ⟨inferInstance, hs'⟩
  let _ : IsNoetherian ℂ (Hom ℂ C (Fin n → ℂ) V) := comoduleHom_isNoetherian_of_finite
  let L : Hom ℂ C T V →ₗ[ℂ] Hom ℂ C (Fin n → ℂ) V :=
    { toFun := fun g ↦ g.comp f
      map_add' := fun _ _ ↦ Hom.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ Hom.ext fun _ ↦ rfl }
  apply Module.Finite.of_injective L
  intro g k hgk
  apply Hom.ext
  intro t
  obtain ⟨w, rfl⟩ := E.surjective t
  exact congrArg (fun a : Hom ℂ C (Fin n → ℂ) V ↦ a w) hgk

include h in
set_option maxHeartbeats 1450000 in
set_option backward.isDefEq.respectTransparency false in
/-- Finite multiplicities on simple compact types imply finite multiplicities
for arbitrary finite-dimensional compact sources. -/
theorem finite_hom_of_coordinate_simple_tests
    (hC : AlgebraicPointsSeparate C) (l : WithConv (C →ₗ[ℂ] ℂ))
    (hl : CompactHecke.IsLeftIntegral l) (h1 : l (1 : C) = 1)
    (T : Type u) [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    (e : TauCeti.Comodule ℂ C T) :
    letI := e; letI := c; Module.Finite ℂ (Hom ℂ C T V) := by
  classical
  suffices H : ∀ (n : ℕ) (U : Type u) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U],
      Module.finrank ℂ U = n → ∀ (d : TauCeti.Comodule ℂ C U),
        letI := d; letI := c; Module.Finite ℂ (Hom ℂ C U V) from H _ T rfl e
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U _ _ _ hn d
    let _ := d
    let _ := c
    rcases subsingleton_or_nontrivial U with hU | hU
    · let _ : Subsingleton (Hom ℂ C U V) := ⟨fun f g ↦ Hom.ext fun x ↦ by
        rw [Subsingleton.elim x 0]
        exact (f.toLinearMap.map_zero).trans (g.toLinearMap.map_zero).symm⟩
      infer_instance
    · by_cases hs : ∀ S : TauCeti.Subcomodule ℂ C U, S = ⊥ ∨ S = ⊤
      · exact finite_hom_of_simple_source c h d hs
      push Not at hs
      obtain ⟨S, hSb, hSt⟩ := hs
      let S₀ := S.toSubmodule
      have htop : S₀ ≠ ⊤ := fun eq ↦ hSt (TauCeti.Subcomodule.ext fun x ↦ by
        change x ∈ S₀ ↔ x ∈ (⊤ : Submodule ℂ U)
        rw [eq])
      have hbot : S₀ ≠ ⊥ := fun eq ↦ hSb (TauCeti.Subcomodule.ext fun x ↦ by
        change x ∈ S₀ ↔ x ∈ (⊥ : Submodule ℂ U)
        rw [eq])
      let _ : FiniteDimensional ℂ ↥S := inferInstanceAs (FiniteDimensional ℂ S₀)
      let _ := S.instComodule
      have hsdim : Module.finrank ℂ S < n := by
        change Module.finrank ℂ S₀ < n
        have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr htop)
        simpa only [finrank_top, hn] using hlt
      have hspos : 0 < Module.finrank ℂ S := by
        change 0 < Module.finrank ℂ S₀
        have hp := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hbot)
        simpa only [finrank_bot] using hp
      let Q := U ⧸ S₀
      let _ : TauCeti.Comodule ℂ C Q := quotient S
      let q : Hom ℂ C U Q := quotientMap S
      have hq : Function.Surjective q.toLinearMap := Submodule.mkQ_surjective S₀
      have hqdim : Module.finrank ℂ Q < n := by
        have hqeq := Submodule.finrank_quotient_add_finrank S₀
        rw [hn] at hqeq
        change Module.finrank ℂ Q + Module.finrank ℂ S = n at hqeq
        omega
      let _ : Module.Finite ℂ (Hom ℂ C S V) := ih _ hsdim S rfl S.instComodule
      let _ : Module.Finite ℂ (Hom ℂ C Q V) := ih _ hqdim Q rfl (quotient S)
      obtain ⟨s, hsc, hs⟩ := CompactHecke.exists_colinear_section d (quotient S) hC l hl h1
        q.toLinearMap q.map_coact hq
      let j : Hom ℂ C Q U := ⟨s, hsc⟩
      let A : U →ₗ[ℂ] U := LinearMap.id - s.comp q.toLinearMap
      let a : Hom ℂ C U U := ⟨A, by
        apply LinearMap.ext
        intro x
        change A.rTensor C (d.coact x) = d.coact (A x)
        have hsq : (s.comp q.toLinearMap).rTensor C (d.coact x) = d.coact (s (q x)) := by
          rw [LinearMap.rTensor_comp_apply]
          have hq' : q.toLinearMap.rTensor C (d.coact x) = (quotient S).coact (q x) :=
            q.map_coact_apply x
          exact (congrArg (s.rTensor C) hq').trans (LinearMap.congr_fun hsc (q x))
        rw [show A.rTensor C = LinearMap.id.rTensor C - (s.comp q.toLinearMap).rTensor C by
          exact LinearMap.rTensor_sub _ _, LinearMap.sub_apply, LinearMap.rTensor_id_apply, hsq]
        change d.coact x - d.coact (s (q x)) = d.coact (x - s (q x))
        exact (map_sub d.coact _ _).symm⟩
      let p : Hom ℂ C U S := a.codRestrict S (fun x ↦ by
        change x - s (q x) ∈ S₀
        apply (Submodule.Quotient.mk_eq_zero S₀).mp
        change q.toLinearMap (x - s (q x)) = 0
        rw [map_sub, show q.toLinearMap (s (q x)) = q.toLinearMap x from LinearMap.congr_fun hs (q x),
          sub_self])
      let L : (Hom ℂ C S V × Hom ℂ C Q V) →ₗ[ℂ] Hom ℂ C U V :=
        { toFun := fun f ↦ f.1.comp p + f.2.comp q
          map_add' := fun f g ↦ Hom.ext fun x ↦ by
            change (f.1 (p x) + g.1 (p x)) + (f.2 (q x) + g.2 (q x)) =
              (f.1 (p x) + f.2 (q x)) + (g.1 (p x) + g.2 (q x))
            abel
          map_smul' := fun r f ↦ Hom.ext fun x ↦ by
            change r • f.1 (p x) + r • f.2 (q x) = r • (f.1 (p x) + f.2 (q x))
            rw [smul_add] }
      apply Module.Finite.of_surjective L
      intro f
      refine ⟨(f.comp S.subtype, f.comp j), Hom.ext fun x ↦ ?_⟩
      change f.toLinearMap (x - s (q x)) + f.toLinearMap (s (q x)) = f.toLinearMap x
      rw [map_sub, sub_add_cancel]

end ClassicalFPP.RationalComodule

namespace ClassicalFPP.PairModule

universe u

variable {C g : Type u} [CommRing C] [HopfAlgebra ℂ C] [LieRing g] [LieAlgebra ℂ g]
  {P : AlgebraicPair C g}

/-- Admissibility of a Harish–Chandra module bounds equivariant maps from
every finite-dimensional rational compact module. -/
theorem finite_compactHom_of_isHarishChandra (X : PairModule.{u} P) (hX : X.IsHarishChandra)
    (hC : RationalComodule.AlgebraicPointsSeparate C) (l : WithConv (C →ₗ[ℂ] ℂ))
    (hl : CompactHecke.IsLeftIntegral l) (h1 : l (1 : C) = 1)
    (T : Type u) [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    (c : TauCeti.Comodule ℂ C T) :
    letI := c; letI := X.coaction; Module.Finite ℂ (Hom ℂ C T X.V) :=
  RationalComodule.finite_hom_of_coordinate_simple_tests X.coaction hX.2 hC l hl h1 T c

end ClassicalFPP.PairModule
