import SharedGK.Subquotients.SubquotientCriterion
import ClassicalFPP.PairHermitianMultiplicity

/-! The image of a prescribed subspace in a simple subquotient. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Langlands.HarishChandra
open ClassicalFPP.Representations

namespace ClassicalFPP.ABPTV

universe u

variable {B g k : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing k] [LieAlgebra ℂ k]
  {P : GKCoordinates B g} [P.Presentation] {K : GKCoordinates B k} [K.Presentation]
  (j : k →ₗ⁅ℂ⁆ g) (hj : j.comp K.inclusion = P.inclusion)
  (had : (j.toLinearMap.rTensor B).comp K.adjoint.coact = P.adjoint.coact.comp j.toLinearMap)
  (T : Representations.{u} K) [Projective T]
  {L R X : Representations.{u} P}

local notation "F" => restrictLieFunctor j hj had

/-- Suppose that the comparison from L to R is surjective on the multiplicity
of T. Pulling back a presentation of a simple constituent X containing T
gives a presentation in L. The image of every subspace of L in X is exactly
the image obtained by first applying the comparison and then using the
given presentation in R. -/
theorem prescribed_pullback (a : L ⟶ R) (hX : X.IsIrreducible)
    (ht : ∃ v : T ⟶ (F).obj X, v ≠ 0)
    (ha : Function.Surjective (fun w : T ⟶ (F).obj L ↦ w ≫ (F).map a))
    {S : Representations.{u} P} (i : S ⟶ R) (q : S ⟶ X) [Mono i] [Epi q] :
    ∃ (N : Representations.{u} P) (k : N ⟶ L) (p : N ⟶ X), Mono k ∧ Epi p ∧
      ∀ V : Submodule ℂ L.V,
        (V.comap (GK.linear k)).map (GK.linear p) =
          ((V.map (GK.linear a)).comap (GK.linear i)).map (GK.linear q) := by
  obtain ⟨N, k, c, hk, he, hlift⟩ := exists_inverseImage_pair a i (GK.injective i)
  have hs : Function.Surjective (linearMap (c ≫ q)) := by
    apply surjective_of_nonzero_of_irreducible _ hX
    obtain ⟨v, hv⟩ := ht
    let _ : Epi ((F).map q) := epi_of_surjective _ (GK.surjective q)
    obtain ⟨s, hs⟩ := Projective.factors v ((F).map q)
    obtain ⟨w, hw⟩ := ha (s ≫ (F).map i)
    intro hz
    apply hv
    apply hom_ext
    refine LinearMap.ext fun x ↦ ?_
    have h : linearMap a (linearMap w x) = linearMap i (linearMap s x) :=
      LinearMap.congr_fun (congrArg linearMap hw) x
    obtain ⟨n, _, hn⟩ := hlift _ _ h
    exact (LinearMap.congr_fun (congrArg linearMap hs) x).symm.trans
      ((congrArg (linearMap q) hn.symm).trans (LinearMap.congr_fun (congrArg linearMap hz) n))
  refine ⟨N, k, c ≫ q, GK.mono_of_injective k hk, GK.epi_of_surjective _ hs, ?_⟩
  intro V
  ext x
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact ⟨GK.linear c n, ⟨GK.linear k n, hn, LinearMap.congr_fun (congrArg GK.linear he) n⟩, rfl⟩
  · rintro ⟨s, ⟨v, hv, heq⟩, rfl⟩
    obtain ⟨n, hn, hn'⟩ := hlift v s heq
    exact ⟨n, show linearMap k n ∈ V from hn.symm ▸ hv, congrArg (linearMap q) hn'⟩

/-- Suppose that the comparison is injective on the multiplicity of T.
The quotient map onto X then factors through the image in R. In particular,
any prescribed subspace reaching X on the left still reaches X on the right. -/
theorem prescribed_image (a : L ⟶ R) (hX : X.IsIrreducible)
    (ht : ∃ v : T ⟶ (F).obj X, v ≠ 0)
    (ha : Function.Injective (fun w : T ⟶ (F).obj L ↦ w ≫ (F).map a))
    {N : Representations.{u} P} (k : N ⟶ L) (p : N ⟶ X) [Mono k] [Epi p] :
    ∃ (S : Representations.{u} P) (i : S ⟶ R) (q : S ⟶ X), Mono i ∧ Epi q ∧
      ∀ V : Submodule ℂ L.V,
        (V.comap (GK.linear k)).map (GK.linear p) ≤
          ((V.map (GK.linear a)).comap (GK.linear i)).map (GK.linear q) := by
  let f := k ≫ a
  let t := kernelInclusion f
  have hzero : t ≫ p = 0 := by
    by_contra hz
    let _ : Epi ((F).map (t ≫ p)) :=
      epi_of_surjective _ (surjective_of_nonzero_of_irreducible (t ≫ p) hX hz)
    obtain ⟨v, hv⟩ := ht
    obtain ⟨w, hw⟩ := Projective.factors v ((F).map (t ≫ p))
    have hwt : (w ≫ (F).map t) ≫ (F).map k = 0 := by
      apply ha
      change ((w ≫ (F).map t) ≫ (F).map k) ≫ (F).map a = 0 ≫ (F).map a
      rw [Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
        show t ≫ k ≫ a = 0 from kernelInclusion_comp f, Functor.map_zero, comp_zero, zero_comp]
    let _ : Mono ((F).map k) := mono_of_injective _ (GK.injective k)
    have hw' : w ≫ (F).map t = 0 := (cancel_mono ((F).map k)).mp (hwt.trans zero_comp.symm)
    rw [Functor.map_comp, ← Category.assoc, hw', zero_comp] at hw
    exact hv hw.symm
  let c := intertwinerToImage f
  have hker : (linearMap c).ker ≤ (linearMap p).ker := by
    rw [ker_intertwinerToImage, ← range_kernelInclusion]
    rintro _ ⟨v, rfl⟩
    exact LinearMap.congr_fun (congrArg linearMap hzero) v
  obtain ⟨q, he⟩ := exists_factor_of_kernel_le c (intertwinerToImage_surjective f) p hker
  let i := ofMap (linearImage f).inclusion (linearImage f).inclusion_intertwines
  have hq : Function.Surjective (linearMap q) := by
    intro x
    obtain ⟨v, hv⟩ := GK.surjective p x
    exact ⟨linearMap c v, (LinearMap.congr_fun (congrArg linearMap he) v).trans hv⟩
  refine ⟨_, i, q, GK.mono_of_injective _ Subtype.val_injective, GK.epi_of_surjective _ hq, ?_⟩
  rintro V _ ⟨v, hv, rfl⟩
  exact ⟨linearMap c v, ⟨linearMap k v, hv, rfl⟩, LinearMap.congr_fun (congrArg linearMap he) v⟩

end ClassicalFPP.ABPTV
