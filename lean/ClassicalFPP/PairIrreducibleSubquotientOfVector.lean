import ClassicalFPP.WeaklyGoodRealization
import ClassicalFPP.CompactTypeDescent
import ClassicalFPP.PairKernels
import ClassicalFPP.RationalPointSeparation
import Mathlib.Order.Zorn

noncomputable section

open CategoryTheory ClassicalFPP.RationalComodule

namespace ClassicalFPP.PairModule

universe u

variable {A g : Type*} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : AlgebraicPair A g}

private def actionInvariant (X : PairModule.{u} P) (S : Submodule ℂ X.V) : Prop :=
  (∀ Y v, v ∈ S → X.action Y v ∈ S) ∧
    (∀ p : A →ₐ[ℂ] ℂ, ∀ v ∈ S, atPoint p X.coaction v ∈ S)

private theorem StableSubmodule.actionInvariant_carrier
    {X : PairModule.{u} P} (S : X.StableSubmodule) :
    letI := X.coaction; actionInvariant X S.carrier.toSubmodule := by
  let _ := X.coaction
  refine ⟨S.stable, fun p v hv ↦ ?_⟩
  let w : S.asPairModule.V := ⟨v, hv⟩
  have h := atPoint_natural p S.inclusion S.inclusion_intertwines.2.symm w
  change atPoint p X.coaction v = S.inclusion (atPoint p S.asPairModule.coaction w) at h
  exact h.symm ▸ (atPoint p S.asPairModule.coaction w).property

/-- A nonzero vector generating a pair module remains nonzero in
some irreducible quotient. -/
private theorem exists_irreducible_quotient_of_generator
    (X : PairModule.{u} P) (hA : AlgebraicPointsSeparate A)
    (x : X.V) (hx : x ≠ 0)
    (hgen : ∀ S : Submodule ℂ X.V, actionInvariant X S → x ∈ S → S = ⊤) :
    ∃ (Y : PairModule.{u} P) (q : X ⟶ Y),
      Y.IsIrreducible ∧ Function.Surjective (linearMap q) ∧ linearMap q x ≠ 0 := by
  let F : Set (Submodule ℂ X.V) := {S | actionInvariant X S ∧ x ∉ S}
  have h₀ : (⊥ : Submodule ℂ X.V) ∈ F := by
    refine ⟨⟨fun Y v hv ↦ ?_, fun p v hv ↦ ?_⟩, fun h ↦ hx ((Submodule.mem_bot ℂ).mp h)⟩
    · rw [(Submodule.mem_bot ℂ).mp hv, map_zero]
      exact Submodule.zero_mem _
    · rw [(Submodule.mem_bot ℂ).mp hv, map_zero]
      exact Submodule.zero_mem _
  have hchain (s : Set (Submodule ℂ X.V)) (hs : s ⊆ F)
      (hc : IsChain (· ≤ ·) s) (S : Submodule ℂ X.V) (hS : S ∈ s) :
      ∃ U ∈ F, ∀ V ∈ s, V ≤ U := by
    have hsne : s.Nonempty := ⟨S, hS⟩
    have hm {v : X.V} : v ∈ sSup s ↔ ∃ U ∈ s, v ∈ U :=
      Submodule.mem_sSup_of_directed hsne hc.directedOn
    refine ⟨sSup s, ⟨⟨fun Z v hv ↦ ?_, fun p v hv ↦ ?_⟩, fun hv ↦ ?_⟩,
      fun U hU ↦ le_sSup hU⟩
    · obtain ⟨U, hU, hv⟩ := hm.mp hv
      exact hm.mpr ⟨U, hU, (hs hU).1.1 Z v hv⟩
    · obtain ⟨U, hU, hv⟩ := hm.mp hv
      exact hm.mpr ⟨U, hU, (hs hU).1.2 p v hv⟩
    · obtain ⟨U, hU, hv⟩ := hm.mp hv
      exact (hs hU).2 hv
  obtain ⟨M, _, hM⟩ := zorn_le_nonempty₀ F hchain ⊥ h₀
  have hInv : actionInvariant X M := hM.1.1
  let N : X.StableSubmodule :=
    ⟨subcomoduleOfAlgebraicPoints hA X.coaction M hInv.2, hInv.1⟩
  let Y := N.quotientPairModule
  let q : X ⟶ Y := ofMap N.projection N.projection_intertwines
  have hq : Function.Surjective (linearMap q) := M.mkQ_surjective
  have hzero (v : X.V) : linearMap q v = 0 ↔ v ∈ M :=
    Submodule.Quotient.mk_eq_zero M
  have hqx : linearMap q x ≠ 0 := fun e ↦ hM.1.2 ((hzero x).mp e)
  refine ⟨Y, q, ⟨nontrivial_of_ne _ _ hqx, fun T hT ↦ ?_⟩, hq, hqx⟩
  let _ := Y.coaction
  let U : Y.StableSubmodule := ⟨T, hT⟩
  let R := T.toSubmodule.comap (linearMap q)
  have hR : actionInvariant X R := by
    constructor
    · intro Z v hv
      change linearMap q (X.action Z v) ∈ T
      have he : linearMap q (X.action Z v) = Y.action Z (linearMap q v) :=
        (morphism_intertwines q).1 Z v
      rw [he]
      exact hT Z (linearMap q v) hv
    · intro p v hv
      change linearMap q (atPoint p X.coaction v) ∈ T
      rw [← atPoint_natural p (linearMap q) (morphism_intertwines q).2.symm v]
      exact U.actionInvariant_carrier.2 p (linearMap q v) hv
  by_cases h : x ∈ R
  · right
    apply top_unique
    intro y _
    obtain ⟨v, rfl⟩ := hq y
    have hv : v ∈ R := (hgen R hR h).symm ▸ Submodule.mem_top
    exact hv
  · left
    have hMR : M ≤ R := by
      intro v hv
      change linearMap q v ∈ T
      rw [(hzero v).mpr hv]
      exact T.toSubmodule.zero_mem
    have he : R = M := le_antisymm (hM.2 ⟨hR, h⟩ hMR) hMR
    apply bot_unique
    intro y hy
    obtain ⟨v, rfl⟩ := hq y
    exact TauCeti.Subcomodule.mem_bot.mpr ((hzero v).mpr (he ▸ (show v ∈ R from hy)))

private theorem exists_stableSubmodule_minimal_of_vector
    (X : PairModule.{u} P) (hA : AlgebraicPointsSeparate A) (x : X.V) :
    ∃ N : X.StableSubmodule, letI := X.coaction
      x ∈ N.carrier ∧
        ∀ R : Submodule ℂ X.V, actionInvariant X R → x ∈ R → N.carrier.toSubmodule ≤ R := by
  let _ := X.coaction
  let F : Set (Submodule ℂ X.V) := {S | actionInvariant X S ∧ x ∈ S}
  let C := sInf F
  have hxC : x ∈ C := Submodule.mem_sInf.mpr fun S hS ↦ hS.2
  have hC : actionInvariant X C := by
    constructor
    · intro Z v hv
      exact Submodule.mem_sInf.mpr fun S hS ↦ hS.1.1 Z v (Submodule.mem_sInf.mp hv S hS)
    · intro p v hv
      exact Submodule.mem_sInf.mpr fun S hS ↦ hS.1.2 p v (Submodule.mem_sInf.mp hv S hS)
  exact ⟨⟨subcomoduleOfAlgebraicPoints hA X.coaction C hC.2, hC.1⟩, hxC,
    fun R hR hxR ↦ sInf_le (show R ∈ F from ⟨hR, hxR⟩)⟩

/-- Every nonzero vector in a pair module has a nonzero image in some
irreducible quotient of the stable submodule generated by that vector. -/
theorem exists_irreducible_subquotient_preserving_vector
    (X : PairModule.{u} P) (hA : AlgebraicPointsSeparate A)
    (x : X.V) (hx : x ≠ 0) :
    ∃ (Y N : PairModule.{u} P) (i : N ⟶ X) (q : N ⟶ Y),
      Y.IsIrreducible ∧ Function.Injective (linearMap i) ∧ Function.Surjective (linearMap q) ∧
        ∃ v : N.V, linearMap i v = x ∧ linearMap q v ≠ 0 := by
  obtain ⟨N, hxC, hmin⟩ := exists_stableSubmodule_minimal_of_vector X hA x
  let i : N.asPairModule ⟶ X := ofMap N.inclusion N.inclusion_intertwines
  let v : N.asPairModule.V := ⟨x, hxC⟩
  have hv : v ≠ 0 := fun h ↦ hx (congrArg (linearMap i) h)
  have hgen (S : Submodule ℂ N.asPairModule.V)
      (hS : actionInvariant N.asPairModule S) (hvS : v ∈ S) : S = ⊤ := by
    let R := S.map (linearMap i)
    have hR : actionInvariant X R := by
      constructor
      · intro Z w hw
        obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hw
        refine Submodule.mem_map.mpr ⟨N.asPairModule.action Z z, hS.1 Z z hz, ?_⟩
        exact (morphism_intertwines i).1 Z z
      · intro p w hw
        obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hw
        refine Submodule.mem_map.mpr ⟨atPoint p N.asPairModule.coaction z, hS.2 p z hz, ?_⟩
        exact (atPoint_natural p (linearMap i) (morphism_intertwines i).2.symm z).symm
    have hxR : x ∈ R := Submodule.mem_map.mpr ⟨v, hvS, rfl⟩
    have hCR := hmin R hR hxR
    apply top_unique
    intro w _
    have hw : linearMap i w ∈ R := hCR w.property
    obtain ⟨z, hz, hz'⟩ := Submodule.mem_map.mp hw
    exact (Subtype.ext hz') ▸ hz
  obtain ⟨Y, q, hY, hq, hqv⟩ :=
    exists_irreducible_quotient_of_generator N.asPairModule hA v hv hgen
  exact ⟨Y, N.asPairModule, i, q, hY, Subtype.val_injective, hq, v, rfl, hqv⟩

/-- Every specified copy of a simple compact type survives injectively in
some irreducible subquotient of the pair module. -/
theorem exists_irreducible_subquotient_preserving_compact_type
    (X : PairModule.{u} P) (hA : AlgebraicPointsSeparate A)
    {T : Type*} [AddCommGroup T] [Module ℂ T] (c : TauCeti.Comodule ℂ A T)
    (hs : letI := c; ∀ S : TauCeti.Subcomodule ℂ A T, S = ⊥ ∨ S = ⊤)
    (f : letI := c; letI := X.coaction; TauCeti.Comodule.Hom ℂ A T X.V)
    (hf : letI := c; letI := X.coaction; f.toLinearMap ≠ 0) :
    ∃ (Y N : PairModule.{u} P) (i : N ⟶ X) (q : N ⟶ Y),
      Y.IsIrreducible ∧ Function.Injective (linearMap i) ∧ Function.Surjective (linearMap q) ∧
        ∃ g : letI := c; letI := N.coaction; TauCeti.Comodule.Hom ℂ A T N.V,
          letI := c; letI := N.coaction; letI := X.coaction
          (linearMap i).comp g.toLinearMap = f.toLinearMap ∧
          Function.Injective ((linearMap q).comp g.toLinearMap) := by
  let _ := c
  let _ := X.coaction
  have hnonzero : ∃ t : T, f t ≠ 0 := by
    by_contra! h
    apply hf
    apply LinearMap.ext
    intro t
    exact h t
  obtain ⟨t, ht⟩ := hnonzero
  obtain ⟨Y, N, i, q, hY, hi, hq, v, hv, hqv⟩ :=
    X.exists_irreducible_subquotient_preserving_vector hA (f t) ht
  let _ := N.coaction
  let _ := Y.coaction
  let S := linearImage i
  let R := S.carrier.toSubmodule.comap f.toLinearMap
  have hR (p : A →ₐ[ℂ] ℂ) (w : T) (hw : w ∈ R) : atPoint p c w ∈ R := by
    change f (atPoint p c w) ∈ S.carrier
    have h : atPoint p X.coaction (f w) = f (atPoint p c w) :=
      atPoint_natural p f.toLinearMap f.map_coact w
    exact h ▸ S.actionInvariant_carrier.2 p (f w) hw
  let U := subcomoduleOfAlgebraicPoints hA c R hR
  have htU : t ∈ U := TauCeti.Comodule.Hom.mem_range.mpr ⟨v, hv⟩
  have hU : U = ⊤ := by
    rcases hs U with h | h
    · have e : t = 0 := TauCeti.Subcomodule.mem_bot.mp (h ▸ htU)
      exact False.elim (ht (by rw [e]; exact map_zero f.toLinearMap))
    · exact h
  have hr (w : T) : f w ∈ LinearMap.range (linearMap i) := by
    have h : w ∈ U := hU.symm ▸ TauCeti.Subcomodule.mem_top w
    exact TauCeti.Comodule.Hom.mem_range.mp h
  let e := LinearEquiv.ofInjective (linearMap i) hi
  let k := e.symm.toLinearMap.comp (f.toLinearMap.codRestrict _ hr)
  have hk (w : T) : linearMap i (k w) = f w := congrArg Subtype.val (e.apply_symm_apply _)
  let g : TauCeti.Comodule.Hom ℂ A T N.V := ⟨k, by
    apply colinear_of_algebraicPoints hA
    intro p w
    apply hi
    have h := atPoint_natural p (linearMap i) (morphism_intertwines i).2.symm (k w)
    change linearMap i (k (atPoint p c w)) = linearMap i (atPoint p N.coaction (k w))
    exact (hk (atPoint p c w)).trans ((atPoint_natural p f.toLinearMap f.map_coact w).symm.trans
      ((congrArg (atPoint p X.coaction) (hk w).symm).trans h))⟩
  let F := (toComoduleHom (morphism_intertwines q)).comp g
  have hv' : g t = v := hi ((hk t).trans hv.symm)
  have hF : F.toLinearMap ≠ 0 := by
    intro h
    have hh := LinearMap.congr_fun h t
    change linearMap q (g t) = 0 at hh
    exact hqv ((congrArg (linearMap q) hv').symm.trans hh)
  exact ⟨Y, N, i, q, hY, hi, hq, g, LinearMap.ext hk,
    simple_hom_injective c Y.coaction hs F hF⟩

/-- A vector generates a smallest stable submodule, and its inclusion
factors through any injective intertwiner whose image contains the vector. -/
theorem exists_stable_submodule_generated_by_vector
    (X : PairModule.{u} P) (hA : AlgebraicPointsSeparate A) (x : X.V) :
    ∃ (N : PairModule.{u} P) (i : N ⟶ X) (v : N.V),
      Function.Injective (linearMap i) ∧ linearMap i v = x ∧
        ∀ (M : PairModule.{u} P) (j : M ⟶ X) (w : M.V),
          Function.Injective (linearMap j) → linearMap j w = x →
            ∃ l : N ⟶ M, l ≫ j = i ∧ linearMap l v = w := by
  let _ := X.coaction
  obtain ⟨N, hxC, hmin⟩ := exists_stableSubmodule_minimal_of_vector X hA x
  let i : N.asPairModule ⟶ X := ofMap N.inclusion N.inclusion_intertwines
  let v : N.asPairModule.V := ⟨x, hxC⟩
  refine ⟨N.asPairModule, i, v, Subtype.val_injective, rfl, fun M j w hj hw ↦ ?_⟩
  let _ := M.coaction
  let R := linearImage j
  have hxr : x ∈ R.carrier := TauCeti.Comodule.Hom.mem_range.mpr ⟨w, hw⟩
  have hCR : N.carrier.toSubmodule ≤ R.carrier.toSubmodule :=
    hmin _ R.actionInvariant_carrier hxr
  have hr (r : N.asPairModule.V) : linearMap i r ∈ LinearMap.range (linearMap j) :=
    TauCeti.Comodule.Hom.mem_range.mp (show linearMap i r ∈ R.carrier from hCR r.property)
  let E := LinearEquiv.ofInjective (linearMap j) hj
  let l := E.symm.toLinearMap.comp ((linearMap i).codRestrict _ hr)
  have hl : (linearMap j).comp l = linearMap i := by
    apply LinearMap.ext
    intro r
    exact congrArg Subtype.val (E.apply_symm_apply _)
  let f : N.asPairModule ⟶ M := ofMap l
    (intertwines_of_injective_comp (morphism_intertwines j) hj (hl ▸ morphism_intertwines i))
  refine ⟨f, hom_ext hl, hj ?_⟩
  exact (LinearMap.congr_fun hl v).trans hw.symm

end ClassicalFPP.PairModule
