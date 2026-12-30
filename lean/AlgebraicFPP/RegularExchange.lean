import AlgebraicFPP.AffineTransport
import AlgebraicFPP.SpecializedConstituent
import ClassicalFPP.AlgebraicKnappStein

/-! The selected constituent of two generically isomorphic affine families. -/

noncomputable section

open CategoryTheory TauCeti.Comodule ClassicalFPP.RationalComodule

namespace ClassicalFPP.Representations

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option backward.isDefEq.respectTransparency false

universe u

variable {B g U : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation] [AddCommGroup U] [Module ℂ U]
  [c : TauCeti.Comodule ℂ B U] [FiniteDimensional ℂ U]
  {X S T : Representations.{u} P} {M N : ℂ → Representations.{u} P}

private theorem exists_type_copy {V : Type u} [AddCommGroup V] [Module ℂ V]
    [TauCeti.Comodule ℂ B V] (hm : Module.finrank ℂ (Hom ℂ B U V) = 1) :
    ∃ i : Hom ℂ B U V, i.toLinearMap ≠ 0 := by
  let _ : Nontrivial (Hom ℂ B U V) := Module.nontrivial_of_finrank_pos (R := ℂ)
    (by rw [hm]; exact Nat.one_pos)
  obtain ⟨i, hi⟩ := exists_ne (0 : Hom ℂ B U V)
  exact ⟨i, fun he ↦ hi (Hom.toLinearMap_injective he)⟩

private theorem normalize_on_copy
    (i : letI := S.coaction; Hom ℂ B U S.V) (hi : letI := S.coaction; i.toLinearMap ≠ 0)
    (j : letI := T.coaction; Hom ℂ B U T.V) (hj : letI := T.coaction; j.toLinearMap ≠ 0)
    (hm : letI := T.coaction; Module.finrank ℂ (Hom ℂ B U T.V) = 1)
    (a : g → Module.End ℂ S.V) (b : g → Module.End ℂ T.V)
    (t : ℂ) (F : S.V →ₗ[ℂ] T.V) (hf : Function.Injective F)
    (hK : F.rTensor B ∘ₗ S.coact = T.coact ∘ₗ F)
    (hl : ∀ A x, F (S.action A x + t • a A x) = T.action A (F x) + t • b A (F x)) :
    ∃ G : S.V →ₗ[ℂ] T.V, G.rTensor B ∘ₗ S.coact = T.coact ∘ₗ G ∧
      (∀ A x, G (S.action A x + t • a A x) = T.action A (G x) + t • b A (G x)) ∧
      ∀ u, G (i u) = j u := by
  let _ := S.coaction
  let _ := T.coaction
  let _ : AddCommGroup (Hom ℂ B U T.V) := Module.addCommMonoidToAddCommGroup ℂ
  let f : Hom ℂ B S.V T.V := ⟨F, hK⟩
  have hj' : j ≠ 0 := fun h ↦ hj (congrArg Hom.toLinearMap h)
  obtain ⟨z, hz⟩ := (finrank_eq_one_iff_of_nonzero' j hj').mp hm (f.comp i)
  have hv (u : U) : z • j u = F (i u) := DFunLike.congr_fun hz u
  have hne : z ≠ 0 := by
    intro h
    apply hi
    apply LinearMap.ext
    intro u
    apply hf
    change F (i u) = F 0
    rw [← hv, h, zero_smul, map_zero]
  let G : Hom ℂ B S.V T.V := z⁻¹ • f
  refine ⟨G.toLinearMap, G.map_coact, ?_, ?_⟩
  · intro A x
    change z⁻¹ • F (S.action A x + t • a A x) =
      T.action A (z⁻¹ • F x) + t • b A (z⁻¹ • F x)
    rw [hl, smul_add, map_smul, map_smul, smul_comm (z⁻¹) t]
  · intro u
    change z⁻¹ • F (i u) = j u
    rw [← hv, inv_smul_smul₀ hne]

/-- A regular change of order on an infinite subset of a complex line
preserves the selected constituent at its origin. Only compact
multiplicity one at the origin is needed. -/
theorem IsSubquotient.of_generically_isomorphic
    (hX : Representations.IsSubquotient X S) (hx : X.IsIrreducible)
    (hB : AlgebraicPointsSeparate B) (hr : IsLinearlyReductive.{u} B)
    (hs : ∀ L : TauCeti.Subcomodule ℂ B U, L = ⊥ ∨ L = ⊤)
    (ho : letI := X.coaction; ∃ v : Hom ℂ B U X.V, v.toLinearMap ≠ 0)
    (hm : letI := S.coaction; Module.finrank ℂ (Hom ℂ B U S.V) = 1)
    (hm' : letI := T.coaction; Module.finrank ℂ (Hom ℂ B U T.V) = 1)
    (hS : S.HasAffineMotion M) (hT : T.HasAffineMotion N)
    (h : Set.Infinite {t | Nonempty (M t ≅ N t)}) :
    Representations.IsSubquotient X T := by
  let _ := S.coaction
  let _ := T.coaction
  obtain ⟨i, hi⟩ := exists_type_copy (U := U) (V := S.V) hm
  obtain ⟨j, hj⟩ := exists_type_copy (U := U) (V := T.V) hm'
  let D := {t | Nonempty (M t ≅ N t)}
  obtain ⟨a, b, hr'⟩ := hS.transport_iso hT hB D (fun _ ht ↦ ht)
  choose F hf hK hl using hr'
  choose G hG hL hn using fun t (ht : t ∈ D) ↦
    normalize_on_copy (S := S) (T := T) i hi j hj hm' a b t (F t ht)
      (hf t ht) (hK t ht) (hl t ht)
  exact hX.of_regular_intertwiners hx hB hr hs ho hm i hi j hj D h G hG a b hL hn

/-- Knapp–Stein operators regular in both directions on an infinite
set give the required generic isomorphisms by the cocycle identity. -/
theorem infinite_iso_of_regular_exchange {ι : Type*}
    {A : ℂ → ι → Representations.{u} P}
    (F : AlgebraicKnappSteinFamily A) (i j : ι)
    (h : Set.Infinite {t | F.regular t i j ∧ F.regular t j i}) :
    Set.Infinite {t | Nonempty (A t i ≅ A t j)} :=
  h.mono (fun t ht ↦ ⟨F.exchangeIso t i j ht.1 ht.2⟩)

end ClassicalFPP.Representations
