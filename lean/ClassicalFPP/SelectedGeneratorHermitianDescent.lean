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

namespace ClassicalFPP.GKModule.InvariantHermitianForm

open GKModule

variable {A g : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [LieRing g] [LieAlgebra ℂ g] {P : PairCoordinates A g} {γ : PairConjugation P}
  {T S Y : GKModule.{u} P}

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

end ClassicalFPP.GKModule.InvariantHermitianForm

namespace ClassicalFPP.BottomLayerSubquotient

open GKModule LieAlgebra Langlands.RealCoveringGroups

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup V] [Module ℂ V] {P : CartanPair A₀ g₀}
  {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  (C : BottomLayerCartan D Q) {X : HarishChandraAction P V} {Z : GKModule.{u} Q.leviPair}
  (S : BottomLayerSubquotient Q Z X)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "hA" => C.ambientPoints
local notation "R" => restrictLieFunctor P.k.incl (P.compactLiePair_inclusion hA)
  (P.compactLiePair_adjoint hA)
local notation "γ" => P.pairCoordinatesConjugation C.realAdjoint
local notation "U" => UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] g₀)

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A form descends to the irreducible quotient if a copy of the
prescribed type generates the source and is nondegenerate, and if
the quotient is injective on the multiplicity space of that type. -/
theorem kernel_eq_leftRadical_of_generator
    (hred : IsLinearlyReductive.{u} A) (hX : X.IsIrreducible)
    (δ : CompactType A₀)
    (j : P.compactTypePairLift hA δ ⟶ (R).obj S.source)
    (hq : letI := δ.action; letI := S.source.coaction; letI := X.compactAction
      Function.Injective (postcompose («U» := Fin δ.dim → ℂ)
        (toComoduleHom (morphism_intertwines S.quotient))))
    (hgen : Submodule.span ℂ
      (Set.range fun d : U × (P.compactTypePairLift hA δ).V ↦
        UniversalEnvelopingAlgebra.lift ℂ S.source.action d.1 (linearMap j d.2)) = ⊤)
    (H : S.source.InvariantHermitianForm γ)
    (hnd : ((H.toForm.comp (linearMap (P := P.compactLiePair hA) j)).compl₂
      (linearMap (P := P.compactLiePair hA) j)).Nondegenerate) :
    ∀ x : S.source.V, linearMap S.quotient x = 0 ↔
      ∀ y : S.source.V, H.toForm x y = 0 := by
  let T := P.compactTypePairLift hA δ
  let j₀ : T.V →ₗ[ℂ] S.source.V := linearMap (P := P.compactLiePair hA) j
  let e : T.V ≃ₗ[ℂ] (Fin δ.dim → ℂ) := ULift.moduleEquiv
  letI : FiniteDimensional ℂ T.V := Module.Finite.equiv e.symm
  letI : Nontrivial (Fin δ.dim → ℂ) := δ.simple.1
  letI : Nontrivial T.V := e.toEquiv.nontrivial
  let hK := P.compactLiePair_preservesBracket hA
  let b := H.restrictLie P.k.incl Subtype.val_injective (P.compactLiePair_inclusion hA)
    (P.compactLiePair_adjoint hA) P.compactLieConjugation (fun _ ↦ rfl)
  have hs : letI := T.coaction; ∀ N : TauCeti.Subcomodule ℂ A T.V, N = ⊥ ∨ N = ⊤ := by
    intro N
    apply (P.compactTypePairLift_irreducible hA δ).2 N
    intro x v hv
    obtain ⟨D, rfl⟩ := P.compactLiePair_full hA x
    letI := T.coaction
    letI := N.instComodule
    let w : N := ⟨v, hv⟩
    have he := (LinearMap.congr_fun (T.differential D) v).trans
      (differential_natural D N.subtype w)
    rw [he]
    exact (TauCeti.Comodule.coactComponent (tangentFunctional A D) w).property
  have hq' : letI := T.coaction; letI := ((R).obj S.source).coaction
      letI := ((R).obj X.toGKModule).coaction
      Function.Injective (postcompose («U» := T.V)
        (toComoduleHom (morphism_intertwines ((R).map S.quotient)))) := by
    letI := T.coaction
    letI : TauCeti.Comodule ℂ A ((R).obj S.source).V := ((R).obj S.source).coaction
    letI : TauCeti.Comodule ℂ A ((R).obj X.toGKModule).V := ((R).obj X.toGKModule).coaction
    letI : TauCeti.Comodule ℂ A S.source.V := S.source.coaction
    letI : TauCeti.Comodule ℂ A X.toGKModule.V := X.compactAction
    letI := δ.action
    let t := comoduleInverse e (transportHom δ.action e).map_coact
    intro f f' hf
    have hcomp : f.comp t = f'.comp t := by
      apply hq
      exact TauCeti.Comodule.Hom.ext fun v ↦ DFunLike.congr_fun hf (t v)
    apply TauCeti.Comodule.Hom.ext
    intro v
    have he := DFunLike.congr_fun hcomp (e v)
    change f (e.symm (e v)) = f' (e.symm (e v)) at he
    simpa only [e.symm_apply_apply] using he
  have hne : H.toForm ≠ 0 := by
    intro hz
    obtain ⟨t, ht⟩ := exists_ne (0 : T.V)
    apply ht
    apply hnd.1
    intro v
    change H.toForm (j₀ t) (j₀ v) = 0
    rw [hz, LinearMap.zero_apply, LinearMap.zero_apply]
  have hX₀ : X.toGKModule.IsIrreducible := hX
  apply H.kernel_eq_leftRadical_of_enveloping_generation hA P.preservesBracket hX₀ hne
    S.quotient S.surjective (Set.range j₀)
  · apply top_unique
    rw [← hgen]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨a, v⟩, rfl⟩
    exact Submodule.subset_span ⟨⟨a, ⟨j₀ v, v, rfl⟩⟩, rfl⟩
  · rintro _ ⟨v, rfl⟩ x hx
    exact b.orthogonal_to_quotient_kernel_of_injective_multiplicity hA hK hred j
      ((R).map S.quotient) hs hq' hnd x hx v

end ClassicalFPP.BottomLayerSubquotient
