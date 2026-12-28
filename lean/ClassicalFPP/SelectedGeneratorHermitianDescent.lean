import ClassicalFPP.SelectedQuotientRadical
import ClassicalFPP.FiniteHermitianDualIso
import ClassicalFPP.PairHermitianDualExact
import ClassicalFPP.CompactTypePairLift
import ClassicalFPP.ExternalBottomLayer
import ClassicalFPP.ComoduleHomCongr

noncomputable section

open CategoryTheory ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option quotPrecheck false

namespace ClassicalFPP.RationalComodule

universe u v

variable {A : Type u} [CommRing A] [HopfAlgebra ℂ A]
  {U V W : Type v}
  [AddCommGroup U] [Module ℂ U] [TauCeti.Comodule ℂ A U]
  [AddCommGroup V] [Module ℂ V] [TauCeti.Comodule ℂ A V]
  [AddCommGroup W] [Module ℂ W] [TauCeti.Comodule ℂ A W]

local notation "Hom" => TauCeti.Comodule.Hom ℂ A

/-- If the quotient map is injective on the multiplicity space of a
simple type, every comodule morphism to that type kills the quotient kernel. -/
theorem map_to_simple_vanishes_on_kernel_of_injective_multiplicity [FiniteDimensional ℂ U]
    (hred : IsLinearlyReductive.{v} A)
    (hs : ∀ S : TauCeti.Subcomodule ℂ A U, S = ⊥ ∨ S = ⊤)
    (q : Hom V W) (hq : Function.Injective (postcompose (U := U) q)) (p : Hom V U)
    (x : V) (hx : q x = 0) : p x = 0 := by
  let N := RationalComodule.kernel q
  let p₀ := p.comp N.subtype
  change p₀ (⟨x, hx⟩ : N) = 0
  by_contra hn
  have hsurj : Function.Surjective p₀ := by
    have hrange : p₀.range = ⊤ := (hs p₀.range).resolve_left (fun hb ↦ hn (by
      have hmem : p₀ (⟨x, hx⟩ : N) ∈ p₀.range := TauCeti.Comodule.Hom.mem_range.mpr ⟨_, rfl⟩
      rwa [hb, TauCeti.Subcomodule.mem_bot] at hmem))
    intro u
    exact TauCeti.Comodule.Hom.mem_range.mp (hrange.symm ▸ TauCeti.Subcomodule.mem_top u)
  obtain ⟨s, hs₀⟩ := postcompose_surjective hred p₀ hsurj (TauCeti.Comodule.Hom.id ℂ A U)
  let g : Hom U V := N.subtype.comp s
  have hg : g ≠ 0 := by
    intro he
    have hz := DFunLike.congr_fun hs₀ (p₀ (⟨x, hx⟩ : N))
    have hg₀ : p (g (p x)) = p₀ ⟨x, hx⟩ := hz
    rw [he, TauCeti.Comodule.Hom.zero_apply, map_zero] at hg₀
    exact hn hg₀.symm
  have hqg : q.comp g = 0 := TauCeti.Comodule.Hom.ext fun v ↦ (s v).property
  apply hg
  apply hq
  change q.comp g = postcompose q 0
  rw [map_zero]
  exact hqg

end ClassicalFPP.RationalComodule

namespace ClassicalFPP.Representations.InvariantHermitianForm

open Representations

variable {A g : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [P.Presentation] {γ : PairConjugation P}
  {T S Y : Representations.{u} P}

/-- Orthogonality to the quotient kernel on a surviving compact type
follows from injectivity on its multiplicity space and nondegeneracy
on the chosen copy. -/
theorem orthogonal_to_quotient_kernel_of_injective_multiplicity
    (hA : AlgebraicPointsSeparate A) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hred : IsLinearlyReductive.{u} A) [FiniteDimensional ℂ T.V]
    (H : S.InvariantHermitianForm γ) (j : T ⟶ S) (q : S ⟶ Y)
    (hs : letI := T.coaction; ∀ N : TauCeti.Subcomodule ℂ A T.V, N = ⊥ ∨ N = ⊤)
    (hq : letI := T.coaction; letI := S.coaction; letI := Y.coaction
      Function.Injective (postcompose (U := T.V) (toComoduleHom (morphism_intertwines q))))
    (hnd : (H.pullback j).toForm.Nondegenerate)
    (x : S.V) (hx : linearMap q x = 0) (v : T.V) :
    H.toForm x (linearMap j v) = 0 := by
  let D := restrictedHermitianDualFunctor γ hA hP
  let e := T.finiteInvariantHermitianDualIso γ hA hP (H.pullback j) hnd
  let p := H.toDualMorphism hA hP ≫ D.map j.op ≫ e.inv
  letI := T.coaction
  letI := S.coaction
  letI := Y.coaction
  let q₀ := toComoduleHom (morphism_intertwines q)
  let p₀ := toComoduleHom (morphism_intertwines p)
  have hx₀ : linearMap p x = 0 :=
    map_to_simple_vanishes_on_kernel_of_injective_multiplicity hred hs q₀ hq p₀ x hx
  have he := T.finiteInvariantHermitianDualIso_inv_evaluation γ hA hP (H.pullback j) hnd
    (linearMap (D.map j.op) (linearMap (H.toDualMorphism hA hP) x)) v
  change (H.pullback j).toForm v (linearMap p x) = _ at he
  rw [hx₀, map_zero] at he
  have hk := restrictedHermitianDualFunctor_evaluation γ hA hP j
    (linearMap (H.toDualMorphism hA hP) x) v
  have hz := he.trans (hk.trans (H.toDualMorphism_evaluation hA hP (linearMap j v) x))
  exact H.hermitian.eq_iff.mp hz.symm

end ClassicalFPP.Representations.InvariantHermitianForm
