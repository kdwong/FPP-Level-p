import ClassicalFPP.RightInductionInverseFilteredCounit
import ClassicalFPP.RightInductionPBWAction

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1100000

open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP

universe u

variable {A₀ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]

namespace BottomLayerCartan

open TauCeti.UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

variable {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {B : Type u} [CommRing B] [HopfAlgebra ℂ B]
  {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)

local notation "hC" => C.ambientPoints
local notation "K" => P.compactLiePair hC
local notation "R" => restrictLieFunctor P.k.incl
  (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)
local notation "U" => UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] g₀)
local notation "ρ" => UniversalEnvelopingAlgebra.lift ℂ
local notation:max "E" n:arg => (R).obj (envelopingPBWPair P.pairCoordinates P.preservesBracket
  hC P.adjoint_differential n)

/-- A compact map into the ambient enveloping span of a second compact map
factors through evaluation at one finite filtration degree. -/
private theorem exists_compactPBW_factor_of_envelopingSpan
    {X : Representations.{u} P.pairCoordinates} {T W : Representations.{u} K}
    [FiniteDimensional ℂ T.V] (f : W ⟶ (R).obj X) (g : T ⟶ (R).obj X)
    (hg : ∀ v, linearMap g v ∈ Submodule.span ℂ
      (Set.range fun d : U × W.V ↦ ρ X.action d.1 (linearMap f d.2))) :
    ∃ (n : ℕ) (e : T ⟶ tensorProduct W (E n) hC),
      e ≫ Q.compactHom_envelopingPBWAction hC n f = g := by
  let a n := Q.compactHom_envelopingPBWAction hC n f
  let S n := (linearMap (a n)).range
  have hmono {m n : ℕ} (hmn : m ≤ n) : S m ≤ S n := by
    let j : (E m).V →ₗ[ℂ] (E n).V :=
      Submodule.inclusion (pbwFiltration_mono ℂ (ℂ ⊗[ℝ] g₀) hmn)
    have he : (linearMap (a n)).comp (TensorProduct.map LinearMap.id j) =
        linearMap (a m) := by
      apply TensorProduct.ext'
      intro w z
      exact (congrArg (linearMap (a n))
        (TensorProduct.map_tmul (LinearMap.id : W.V →ₗ[ℂ] W.V) j w z)).trans
          ((Q.compactHom_envelopingPBWAction_apply hC n f w (j z)).trans
            (Q.compactHom_envelopingPBWAction_apply hC m f w z).symm)
    rintro _ ⟨v, rfl⟩
    exact ⟨TensorProduct.map LinearMap.id j v, LinearMap.congr_fun he v⟩
  have hspan (y : X.V) (hy : y ∈ Submodule.span ℂ
      (Set.range fun d : U × W.V ↦ ρ X.action d.1 (linearMap f d.2))) :
      ∃ n, y ∈ S n := by
    induction hy using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨⟨u, w⟩, rfl⟩ := hx
        obtain ⟨n, hn⟩ := exists_mem_pbwFiltration ℂ (ℂ ⊗[ℝ] g₀) u
        let z : (E n).V := ⟨u, hn⟩
        exact ⟨n, w ⊗ₜ[ℂ] z, Q.compactHom_envelopingPBWAction_apply hC n f w z⟩
    | zero => exact ⟨0, (S 0).zero_mem⟩
    | add x y _ _ hx hy =>
        obtain ⟨m, hm⟩ := hx
        obtain ⟨n, hn⟩ := hy
        exact ⟨max m n, (S (max m n)).add_mem (hmono (le_max_left _ _) hm)
          (hmono (le_max_right _ _) hn)⟩
    | smul c x _ hx =>
        obtain ⟨n, hn⟩ := hx
        exact ⟨n, (S n).smul_mem c hn⟩
  have hfinite (v : T.V) : ∃ n, linearMap g v ∈ S n := hspan _ (hg v)
  let b := Module.finBasis ℂ T.V
  let d i := (hfinite (b i)).choose
  let n := Finset.univ.sup d
  have hmem (v : T.V) : linearMap g v ∈ S n := by
    rw [← b.sum_repr v, map_sum]
    apply Submodule.sum_mem
    intro i hi
    rw [map_smul]
    exact (S n).smul_mem _ (hmono (Finset.le_sup (f := d) hi) (hfinite (b i)).choose_spec)
  letI := T.coaction
  letI := X.coaction
  let gh := toComoduleHom (morphism_intertwines g)
  have hlift := SectionThree.liftCompactMapThroughImage C.ambient_isLinearlyReductive (a n) gh hmem
  obtain ⟨e, he⟩ := hlift
  refine ⟨n, (fullCompactHomEquiv (P.compactLiePair_full hC) T _).symm e, ?_⟩
  apply hom_ext
  exact LinearMap.ext he

/-- A nonzero shifted compact occurrence generates a submodule containing
the prescribed lowest compact type. The determining map can therefore be
chosen in a finite enveloping filtration degree. -/
theorem exists_reverseCompactPBW_of_restrictedCounit
    (Z : Representations.{u} Q.leviPair) (hZ : Z.IsIrreducible)
    (lam : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z lam)
    (τ : LeviCompactType B) (ξ μ a : C.Weight)
    (hτ : C.IsLeviHighestWeight τ ξ) (hτocc : τ.Occurs Z.coaction)
    (hshift : μ = ξ + C.noncompactShift) («hλ» : C.IsLambdaA μ a)
    (hq : C.ContainsLambdaAParabolic a) (δ : CompactType A₀) (hδ : D.IsHighestWeight δ μ)
    (σ : LeviCompactType B) (ζ : C.Weight) (κ : CompactType A₀)
    (hσ : C.IsLeviHighestWeight σ ζ) (hσocc : σ.Occurs Z.coaction)
    (hκ : D.IsHighestWeight κ (ζ + C.noncompactShift))
    (k : ℕ) (hk : k + 1 = Q.degree)
    (f : P.compactTypePairLift hC κ ⟶ (R).obj (Q.rightCohomologicalInduction Q.degree Z))
    (hf : f ≠ 0) :
    ∃ (n : ℕ) (e : P.compactTypePairLift hC δ ⟶
        tensorProduct (P.compactTypePairLift hC κ) (E n) hC),
      e ≫ Q.compactHom_envelopingPBWAction hC n f ≠ 0 := by
  let I := Q.rightCohomologicalInduction Q.degree Z
  let W := P.compactTypePairLift hC κ
  let T := P.compactTypePairLift hC δ
  letI := δ.action
  letI : FiniteDimensional ℂ T.V := Module.Finite.equiv ULift.moduleEquiv.symm
  letI := I.coaction
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₀)) :=
    Module.Finite.of_injective P.inclusion.toLinearMap P.injective_inclusion
  let S := Submodule.span ℂ (Set.range fun d : U × W.V ↦ ρ I.action d.1 (linearMap f d.2))
  have hfS (v : W.V) : linearMap f v ∈ S := by
    refine Submodule.subset_span («R» := ℂ) (M := I.V) ?_
    exact ⟨(1, v), LinearMap.congr_fun (map_one (ρ I.action)) (linearMap f v)⟩
  have hstable (x : ℂ ⊗[ℝ] g₀) (v : I.V) (hv : v ∈ S) : I.action x v ∈ S := by
    induction hv using Submodule.span_induction with
    | mem y hy =>
        obtain ⟨⟨u, w⟩, rfl⟩ := hy
        refine Submodule.subset_span («R» := ℂ) (M := I.V) ?_
        refine ⟨(UniversalEnvelopingAlgebra.ι ℂ x * u, w), ?_⟩
        exact (LinearMap.congr_fun (map_mul (ρ I.action) (UniversalEnvelopingAlgebra.ι ℂ x) u)
          (linearMap f w)).trans (LinearMap.congr_fun (UniversalEnvelopingAlgebra.lift_ι_apply
            ℂ I.action x) (ρ I.action u (linearMap f w)))
    | zero => simpa only [map_zero] using S.zero_mem
    | add v w _ _ hv hw => simpa only [map_add] using S.add_mem hv hw
    | smul c v _ hv => simpa only [map_smul] using S.smul_mem c hv
  let N : I.StableSubmodule :=
    ⟨lieStableSubcomoduleOfConnected hC C.ambientConnected S (fun x v hv ↦
      (LinearMap.congr_fun (I.differential x) v) ▸ hstable (P.inclusion x) v hv), hstable⟩
  let M := N.asGK
  let i : M ⟶ I := ofMap N.inclusion N.inclusion_intertwines
  have hi : Function.Injective (linearMap i) := Subtype.val_injective
  letI : Mono i := mono_of_injective _ hi
  letI := W.coaction
  letI := M.coaction
  let fI := P.compactRestrictionHomEquiv hC W I f
  let f' : W ⟶ (R).obj M :=
    (P.compactRestrictionHomEquiv hC W M).symm (N.codRestrictHom fI hfS)
  have hfi : f' ≫ (R).map i = f := by apply hom_ext; rfl
  have hf' : f' ≠ 0 := by
    intro he
    exact hf (hfi.symm.trans (by rw [he, zero_comp]))
  have hinducingSubquotient := C.inducing_subquotient_of_restrictedInductionNilradical
    Z hZ lam hχ τ ξ μ a hτ hτocc hshift «hλ» hq M i σ ζ κ hσ hσocc hκ f' hf' k hk
  obtain ⟨Y, j, q, hj, hq'⟩ := hinducingSubquotient
  have hocc : τ.Occurs (Q.nilradicalCohomology C.leviPoints M Q.noncompactRadicalDegree).coaction := by
    letI := τ.action
    letI := Y.coaction
    letI := Z.coaction
    letI := (Q.nilradicalCohomology C.leviPoints M Q.noncompactRadicalDegree).coaction
    obtain ⟨g, hg⟩ := hτocc
    have hlift := postcompose_surjective C.levi_isLinearlyReductive
      (toComoduleHom (morphism_intertwines q)) hq' g
    obtain ⟨g', hg'⟩ := hlift
    refine ⟨(toComoduleHom (morphism_intertwines j)).comp g', ?_⟩
    intro hzero
    apply hg
    apply LinearMap.ext
    intro w
    have hw : g' w = 0 := by
      apply hj
      exact (LinearMap.congr_fun hzero w).trans ((linearMap j).map_zero).symm
    change g w = 0
    calc
      g w = linearMap q (g' w) := (DFunLike.congr_fun hg' w).symm
      _ = 0 := by rw [hw, map_zero]
  have hbound (δ' : CompactType A₀) (η : C.Weight) (hδ' : δ'.Occurs M.coaction)
      (hη : D.IsHighestWeight δ' η) : (μ C.compactGrading).re ≤ (η C.compactGrading).re := by
    refine C.rightInduction_occurring_grading_ge Z lam hχ τ ξ μ hτ hτocc hshift Q.degree δ' η ?_ hη
    letI := δ'.action
    obtain ⟨g, hg⟩ := hδ'
    refine ⟨(toComoduleHom (morphism_intertwines i)).comp g, ?_⟩
    intro hzero
    apply hg
    apply LinearMap.ext
    intro w
    apply hi
    exact (LinearMap.congr_fun hzero w).trans ((linearMap i).map_zero).symm
  have hδM : δ.Occurs M.coaction := by
    by_contra habs
    exact C.prescribedLeviCohomology_not_occurs_of_pairGradingBound M
      C.ambient_isLinearlyReductive C.levi_isLinearlyReductive δ μ a hbound
      habs hδ «hλ» hq τ ξ hτ hshift hocc
  have hlift := C.exists_compactLiftHom_of_occurs δ M hδM
  obtain ⟨g', hg'⟩ := hlift
  have hgI : g' ≫ (R).map i ≠ 0 := by
    intro hz
    apply hg'
    apply hom_ext
    apply LinearMap.ext
    intro v
    apply hi
    exact (LinearMap.congr_fun (congrArg linearMap hz) v).trans ((linearMap i).map_zero).symm
  have hfactor := C.exists_compactPBW_factor_of_envelopingSpan f (g' ≫ (R).map i)
    (fun v ↦ (linearMap g' v).property)
  obtain ⟨n, e, he⟩ := hfactor
  refine ⟨n, e, ?_⟩
  rw [he]
  exact hgI

end BottomLayerCartan

end ClassicalFPP
