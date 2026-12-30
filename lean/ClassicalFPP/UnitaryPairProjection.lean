import ClassicalFPP.UnitaryPairDecomposition
import ClassicalFPP.RationalHermitianQuotient
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Orthogonal retractions using only compact admissibility. -/

noncomputable section
open CategoryTheory ClassicalFPP.RationalComodule WithConv
set_option autoImplicit false

namespace ClassicalFPP.Representations

variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation] {X Y : Representations.{0} P} {γ : PairConjugation P}
  (H : X.InvariantHermitianForm γ) (hp : ∀ x : X.V, x ≠ 0 → 0 < (H.toForm x x).re)

section Compact
variable {U : Type} [AddCommGroup U] [Module ℂ U] (c : TauCeti.Comodule ℂ A U)
  (j : U →ₗ[ℂ] X.V) (hj : Function.Injective j)
  (hc : ∀ p : A →ₐ[ℂ] ℂ, ∀ u, atPoint p X.coaction (j u) = j (atPoint p c u))

include hp hj in
private theorem pair_unique (y z : U) (e : ∀ u, H.toForm (j y) (j u) = H.toForm (j z) (j u)) :
    y = z := by
  apply hj
  apply sub_eq_zero.mp
  by_contra h
  have he : H.toForm (j y - j z) (j y - j z) = 0 := by
    rw [map_sub H.toForm, LinearMap.sub_apply, ← map_sub, e (y - z), sub_self]
  simpa only [he, Complex.zero_re, lt_self_iff_false] using hp _ h

include hp hj hc in
private theorem compact_projection (hA : AlgebraicPointsSeparate A)
    (hex : ∀ x : X.V, ∃ y : U, ∀ u, H.toForm (j y) (j u) = H.toForm x (j u)) :
    letI := X.coaction
    letI := c
    ∃ f : TauCeti.Comodule.Hom ℂ A X.V U, ∀ x u, H.toForm (j (f x)) (j u) = H.toForm x (j u) := by
  let _ := X.coaction
  let _ := c
  choose p h using hex
  let f : X.V →ₗ[ℂ] U :=
    { toFun := p
      map_add' := fun x y ↦ pair_unique H hp j hj _ _ fun u ↦ by
        simp only [h, map_add, LinearMap.add_apply]
      map_smul' := fun a x ↦ pair_unique H hp j hj _ _ fun u ↦ by
        simp only [h, map_smul, map_smulₛₗ, LinearMap.smul_apply, RingHom.id_apply] }
  have hf (x : X.V) (u : U) : H.toForm (j (f x)) (j u) = H.toForm x (j u) := h x u
  refine ⟨⟨f, colinear_of_algebraicPoints hA (c := X.coaction) (d := c) f ?_⟩, hf⟩
  intro k x
  apply pair_unique H hp j hj
  intro u
  let t := γ.coordinate.point (toConv k)
  let v := atPoint (t⁻¹).ofConv c u
  have hv : atPoint t.ofConv X.coaction (j v) = j u := by
    rw [hc]
    unfold v
    rw [← atPoint_convMul, mul_inv_cancel, atPoint_convOne]
  have ht : γ.coordinate.point t = toConv k := γ.coordinate.point_involutive _
  rw [hf, ← hc, ← hv, ← show (γ.coordinate.point t).ofConv = k from congrArg ofConv ht,
    H.compactInvariant, H.compactInvariant, hf]

include hp hj hc in
private theorem finite_compact_projection [FiniteDimensional ℂ U] (hA : AlgebraicPointsSeparate A) :
    letI := X.coaction
    letI := c
    ∃ f : TauCeti.Comodule.Hom ℂ A X.V U, ∀ x u, H.toForm (j (f x)) (j u) = H.toForm x (j u) := by
  apply compact_projection H hp c j hj hc hA
  let b : U →ₗ⋆[ℂ] Module.Dual ℂ U := j.dualMap.comp (H.toForm.comp j)
  have hb : (LinearMap.range b).dualCoannihilator = ⊥ := by
    apply bot_unique
    intro u hu
    have he : H.toForm (j u) (j u) = 0 :=
      (Submodule.mem_dualCoannihilator u).mp hu (b u) ⟨u, rfl⟩
    apply (Submodule.mem_bot ℂ).mpr
    by_contra h
    have hn : j u ≠ 0 := fun e ↦ h (hj (e.trans (map_zero _).symm))
    simpa only [he, Complex.zero_re, lt_self_iff_false] using hp _ hn
  have ht : LinearMap.range b = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := LinearMap.range b),
      hb, Submodule.dualAnnihilator_bot]
  intro x
  obtain ⟨y, hy⟩ := LinearMap.range_eq_top.mp ht (j.dualMap (H.toForm x))
  exact ⟨y, LinearMap.congr_fun hy⟩

end Compact


variable (i : Y ⟶ X) (hi : Function.Injective (linearMap i))

include hi hp in
private theorem projection_to_finite (hA : AlgebraicPointsSeparate A)
    (S : letI := Y.coaction; TauCeti.Subcomodule ℂ A Y.V)
    (hS : letI := Y.coaction; Module.Finite ℂ S.toSubmodule) :
    letI := X.coaction
    letI := Y.coaction
    ∃ f : TauCeti.Comodule.Hom ℂ A X.V Y.V, ∀ x, f x ∈ S ∧
      ∀ y ∈ S, H.toForm (linearMap i (f x)) (linearMap i y) = H.toForm x (linearMap i y) := by
  let _ := X.coaction
  let _ := Y.coaction
  let _ : FiniteDimensional ℂ S := hS
  let j := (toComoduleHom (morphism_intertwines i)).comp S.subtype
  obtain ⟨p, h⟩ := finite_compact_projection H hp S.instComodule j.toLinearMap
    (hi.comp Subtype.val_injective) (fun k ↦ atPoint_natural k _ j.map_coact) hA
  exact ⟨S.subtype.comp p, fun x ↦ ⟨(p x).property, fun y hy ↦ h x ⟨y, hy⟩⟩⟩

include hp hi in
/-- Fix a vector x in a finite compact module T. Admissibility puts every
value at x of a compact map from T into Y in one finite compact submodule S.
The projections onto S and onto any larger finite compact submodule then
agree at x. -/
private theorem exists_projection_vector (hA : AlgebraicPointsSeparate A)
    (hY : Y.CompactAdmissible) (x : X.V) :
    ∃ z, ∀ y, H.toForm (linearMap i z) (linearMap i y) = H.toForm x (linearMap i y) := by
  let _ := X.coaction
  let _ := Y.coaction
  obtain ⟨T, hT, hx⟩ := TauCeti.Subcomodule.exists_finite_subcomodule_mem (C := A) (R := ℂ) x
  let _ : FiniteDimensional ℂ T := hT
  let _ : Module.Finite ℂ (TauCeti.Comodule.Hom ℂ A T Y.V) := hY T T.instComodule
  let ev : TauCeti.Comodule.Hom ℂ A T Y.V →ₗ[ℂ] Y.V :=
    { toFun := fun f ↦ f ⟨x, hx⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  obtain ⟨S, hS, hle⟩ := TauCeti.Subcomodule.exists_finite_subcomodule_of_fg (C := A)
    ev.range (Module.Finite.iff_fg.mp (Module.Finite.range ev))
  obtain ⟨p, h⟩ := projection_to_finite H hp i hi hA S hS
  refine ⟨p x, fun y ↦ ?_⟩
  obtain ⟨U, hU, hy⟩ := TauCeti.Subcomodule.exists_finite_subcomodule_mem (C := A) (R := ℂ) y
  have hSU : Module.Finite ℂ (S ⊔ U).toSubmodule := Submodule.finite_sup S.toSubmodule U.toSubmodule
  obtain ⟨q, hq⟩ := projection_to_finite H hp i hi hA (S ⊔ U) hSU
  have hm : q x ∈ S := hle (show q x ∈ ev.range from ⟨q.comp T.subtype, rfl⟩)
  have hs : S ≤ S ⊔ U := le_sup_left
  have hu : U ≤ S ⊔ U := le_sup_right
  have he : p x = q x := by
    let j := (linearMap i).comp S.toSubmodule.subtype
    have e := pair_unique H hp j (hi.comp Subtype.val_injective)
      ⟨p x, (h x).1⟩ ⟨q x, hm⟩ (fun u ↦
        ((h x).2 u u.property).trans ((hq x).2 u (hs u.property)).symm)
    exact congrArg Subtype.val e
  rw [he]
  exact (hq x).2 y (hu hy)

include hi in
theorem exists_orthogonal_retraction (hA : AlgebraicPointsSeparate A)
    (hu : X.IsUnitarizable γ) (hY : Y.CompactAdmissible) :
    ∃ p : X ⟶ Y, i ≫ p = 𝟙 Y := by
  obtain ⟨b, hb⟩ := hu
  let _ := X.coaction
  let _ := Y.coaction
  obtain ⟨p, h⟩ := compact_projection b hb Y.coaction (linearMap i) hi
    (fun k ↦ atPoint_natural k _ (morphism_intertwines i).2.symm) hA
    (exists_projection_vector b hb i hi hA hY)
  have hL : X.Intertwines Y p.toLinearMap := by
    refine ⟨fun Z x ↦ ?_, p.map_coact.symm⟩
    apply pair_unique b hb (linearMap i) hi
    intro y
    change b.toForm (linearMap i (p (X.action Z x))) (linearMap i y) =
      b.toForm (linearMap i (Y.action Z (p x))) (linearMap i y)
    have hi' (z : g) (u : Y.V) : linearMap i (Y.action z u) = X.action z (linearMap i u) :=
      (morphism_intertwines i).1 z u
    rw [h, hi', b.lieInvariant, b.lieInvariant, ← hi', ← map_neg, h]
  refine ⟨ofMap p.toLinearMap hL, hom_ext (LinearMap.ext fun x ↦ ?_)⟩
  exact pair_unique b hb (linearMap i) hi (p (linearMap i x)) x (h _)

theorem finite_irreducible_sum_of_admissible (hA : AlgebraicPointsSeparate A)
    (hu : X.IsUnitarizable γ) (ha : X.CompactAdmissible)
    (hg : letI := X.envelopingModule; Module.Finite (UniversalEnvelopingAlgebra ℂ g) X.V) :
    X.HasFiniteIrreducibleSum :=
  finite_sum_of_retractions (finite_endomorphisms_of_generators ha hg)
    (fun f hf ↦ exists_orthogonal_retraction f hf hA hu (ha.of_injective f hf))

end ClassicalFPP.Representations
