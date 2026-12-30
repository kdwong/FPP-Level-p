import AlgebraicFPP.SpecializedGraph
import AlgebraicFPP.MultiplicityOneRetraction
import ClassicalFPP.CompactTypeSubquotientTransfer

/-! A simple constituent under a change of order, including singular parameters. -/

noncomputable section

open CategoryTheory TauCeti.Comodule ClassicalFPP.RationalComodule

namespace ClassicalFPP.Representations

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option backward.isDefEq.respectTransparency false

universe u

variable {B g U : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation] [AddCommGroup U] [Module ℂ U]
  [c : TauCeti.Comodule ℂ B U] [FiniteDimensional ℂ U]

private theorem retraction_on_copy {V : Type u} [AddCommGroup V] [Module ℂ V]
    [TauCeti.Comodule ℂ B V] (i : Hom ℂ B U V) (hi : i ≠ 0)
    (hm : Module.finrank ℂ (Hom ℂ B U V) = 1) (p : Hom ℂ B V U) (hp : ∀ u, p (i u) = u)
    (f : Hom ℂ B U V) (u : U) : i (p (f u)) = f u := by
  let _ : AddCommGroup (Hom ℂ B U V) := Module.addCommMonoidToAddCommGroup ℂ
  obtain ⟨z, hz⟩ := (finrank_eq_one_iff_of_nonzero' i hi).mp hm f
  have h : z • i u = f u := DFunLike.congr_fun hz u
  change i.toLinearMap (p.toLinearMap (f u)) = f u
  simp only [← h, map_smul, show p.toLinearMap (i u) = u from hp u]
  <;> rfl

variable {X S T : Representations.{u} P}

/-- Let the actions at zero belong to affine families on fixed compact
modules. Suppose that on an infinite set of parameters there are
intertwiners carrying the specified copy of a simple compact type to
a fixed copy in the target. If its source multiplicity is one, every
simple source constituent containing this type occurs in the target
at zero. No operator at zero is assumed. -/
theorem IsSubquotient.of_regular_intertwiners
    (hX : Representations.IsSubquotient X S) (hx : X.IsIrreducible)
    (hB : AlgebraicPointsSeparate B) (hr : IsLinearlyReductive.{u} B)
    (hs : ∀ N : TauCeti.Subcomodule ℂ B U, N = ⊥ ∨ N = ⊤)
    (ho : letI := X.coaction; ∃ v : Hom ℂ B U X.V, v.toLinearMap ≠ 0)
    (hm : letI := S.coaction; Module.finrank ℂ (Hom ℂ B U S.V) = 1)
    (i : letI := S.coaction; Hom ℂ B U S.V) (hi : letI := S.coaction; i.toLinearMap ≠ 0)
    (j : letI := T.coaction; Hom ℂ B U T.V) (hj : letI := T.coaction; j.toLinearMap ≠ 0)
    (D : Set ℂ) (hD : D.Infinite)
    (F : ∀ t : ℂ, t ∈ D → S.V →ₗ[ℂ] T.V)
    (hK : ∀ t ht, (F t ht).rTensor B ∘ₗ S.coact = T.coact ∘ₗ F t ht)
    (a : g → Module.End ℂ S.V) (b : g → Module.End ℂ T.V)
    (hLie : ∀ t ht A x, F t ht (S.action A x + t • a A x) =
      T.action A (F t ht x) + t • b A (F t ht x))
    (hn : ∀ t ht u, F t ht (i u) = j u) :
    Representations.IsSubquotient X T := by
  let _ := S.coaction
  let _ := T.coaction
  let _ := X.coaction
  let _ : AddCommGroup (Hom ℂ B U S.V) := Module.addCommMonoidToAddCommGroup ℂ
  have hi' : i ≠ 0 := fun h ↦ hi (congrArg Hom.toLinearMap h)
  obtain ⟨p, hp⟩ := exists_type_retraction hB hr hs i hi
  obtain ⟨q, hq⟩ := exists_type_retraction hB hr hs j hj
  have hc (t : ℂ) (ht : t ∈ D) (x : S.V) : p.toLinearMap x = q.toLinearMap (F t ht x) := by
    let f : Hom ℂ B S.V T.V := ⟨F t ht, hK t ht⟩
    have he : p = q.comp f := by
      apply hom_ext_of_multiplicity_one hB hr i hi' hm
      intro u
      change p (i u) = q (F t ht (i u))
      rw [hn, hp, hq]
    exact DFunLike.congr_fun he x
  obtain ⟨W, r, s, hlift, heq, hjoint⟩ := exists_specialized_graph S T hB D hD F hK a b hLie
  let _ := W.coaction
  have he := heq U p.toLinearMap q.toLinearMap hc
  obtain ⟨v, hv⟩ := ho
  refine IsSubquotient.transfer_of_multiplicity_maps (U := U) hr r s ?_ ?_ hx
    ⟨v, fun h ↦ hv (congrArg Hom.toLinearMap h)⟩ hX
  · intro f
    obtain ⟨z, hz⟩ := (finrank_eq_one_iff_of_nonzero' i hi').mp hm f
    have hmem (u : U) : f u ∈ (linearMap r).range := by
      obtain ⟨w, hw, _⟩ := hlift (i u) (j u) (fun t ht ↦ hn t ht u)
      exact ⟨z • w, by rw [map_smul, hw]; exact DFunLike.congr_fun hz u⟩
    obtain ⟨l, hl⟩ := SectionThree.liftCompactMapThroughImage hr r f hmem
    exact ⟨l, Hom.ext hl⟩
  · intro f g h
    apply Hom.ext
    intro u
    have hu : linearMap s (f u) = linearMap s (g u) := DFunLike.congr_fun h u
    refine hjoint _ _ ?_ hu
    let R := toComoduleHom (morphism_intertwines r)
    have hf : i (p (linearMap r (f u))) = linearMap r (f u) :=
      retraction_on_copy i hi' hm p hp (R.comp f) u
    have hg : i (p (linearMap r (g u))) = linearMap r (g u) :=
      retraction_on_copy i hi' hm p hp (R.comp g) u
    exact hf.symm.trans ((congrArg i ((he (f u)).trans
      ((congrArg q.toLinearMap hu).trans (he (g u)).symm))).trans hg)

end ClassicalFPP.Representations
