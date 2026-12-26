import ClassicalFPP.SectionThreeRealization
import ClassicalFPP.HarishChandraSubquotients
import ClassicalFPP.PairProducts

noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti.Comodule
open ClassicalFPP.GKModule ClassicalFPP.RationalComodule

namespace ClassicalFPP.SectionThree

universe u v

variable {B g : Type u} {U : Type v} [CommRing B] [Bialgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : PairCoordinates B g} [AddCommGroup U] [Module ℂ U]
  [TauCeti.Comodule ℂ B U] [FiniteDimensional ℂ U]

local notation "M" X => @Hom ℂ B U (GKModule.V X) _ _ _ _ _ _ inferInstance _ _ (GKModule.coaction X)
local notation "rational" f => toComoduleHom (morphism_intertwines f)

theorem liftCompactMapThroughImage (hB : IsLinearlyReductive.{u} B)
    {W Y : GKModule.{u} P} (f : W ⟶ Y) (t : M Y)
    (ht : ∀ x, t x ∈ (linearMap f).range) :
    ∃ s : M W, ∀ x, linearMap f (s x) = t x := by
  letI := W.coaction
  letI := Y.coaction
  let a := rational f
  let R := a.range
  letI := R.instComodule
  let p : Hom ℂ B W.V R := a.codRestrict R a.mem_range_self
  let j : Hom ℂ B U R := t.codRestrict R
    (fun x ↦ Hom.mem_range.mpr (ht x))
  have hp : Function.Surjective p := by
    intro y
    obtain ⟨x, hx⟩ := Hom.mem_range.mp y.property
    exact ⟨x, Subtype.ext hx⟩
  obtain ⟨s, hs⟩ := postcompose_surjective hB p hp j
  exact ⟨s, fun x ↦ congrArg Subtype.val (DFunLike.congr_fun hs x)⟩

private theorem surjective_to_irreducible {N L : GKModule.{u} P}
    (hL : L.IsIrreducible) (f : N ⟶ L) (hf : f ≠ 0) :
    Function.Surjective (linearMap f) := by
  letI := N.coaction
  letI := L.coaction
  let S := linearImage f
  rcases hL.2 S.carrier S.stable with hS | hS
  · exfalso
    apply hf
    apply hom_ext
    ext v
    have hv := (rational f).mem_range_self v
    change linearMap f v ∈ S.carrier at hv
    rw [hS] at hv
    change linearMap f v ∈ (⊥ : Submodule ℂ L.V) at hv
    rw [Submodule.mem_bot] at hv
    exact hv
  · intro v
    have hv : v ∈ S.carrier := by
      rw [hS]
      exact TauCeti.Subcomodule.mem_top v
    exact Hom.mem_range.mp hv

/-- An irreducible subquotient detected by a finite-dimensional compact
coefficient passes across two exact sequences when the obstruction
modules admit no maps from that coefficient. -/
theorem _root_.ClassicalFPP.GKModule.IsSubquotient.transfer_of_compactMultiplicity
    (hB : IsLinearlyReductive.{u} B)
    {W Y X D C L : GKModule.{u} P} (f : W ⟶ Y) (p : W ⟶ X)
    (d : D ⟶ W) (c : Y ⟶ C)
    (hex₁ : LinearMap.range (linearMap f) = LinearMap.ker (linearMap c))
    (hex₂ : LinearMap.range (linearMap d) = LinearMap.ker (linearMap p))
    (hD : ∀ s : M D, s = 0) (hC : ∀ s : M C, s = 0)
    (hL : L.IsIrreducible) (hT : ∃ t : M L, t ≠ 0)
    (hsub : GKModule.IsSubquotient L Y) :
    GKModule.IsSubquotient L X := by
  obtain ⟨N, i, q, hi, hq⟩ := hsub
  obtain ⟨t, ht⟩ := hT
  letI := D.coaction
  letI := W.coaction
  letI := N.coaction
  letI := Y.coaction
  letI := L.coaction
  letI := C.coaction
  obtain ⟨s, hs⟩ := postcompose_surjective hB (rational q) hq t
  have hs' (x : U) : linearMap q (s x) = t x := DFunLike.congr_fun hs x
  have hmem (x : U) : linearMap i (s x) ∈ (linearMap f).range := by
    rw [hex₁]
    exact LinearMap.mem_ker.mpr
      (DFunLike.congr_fun (hC ((rational (i ≫ c)).comp s)) x)
  obtain ⟨e, he⟩ := liftCompactMapThroughImage hB f ((rational i).comp s) hmem
  let Z := productPair W N
  let k : Z ⟶ Y := productFst W N ≫ f - productSnd W N ≫ i
  let K := (linearKernel k).asGKModule
  let a : K ⟶ W := kernelInclusion k ≫ productFst W N
  let b : K ⟶ N := kernelInclusion k ≫ productSnd W N
  have hab : a ≫ f = b ≫ i := by
    apply sub_eq_zero.mp
    simpa only [a, b, k, Category.assoc, Preadditive.comp_sub] using kernelInclusion_comp k
  letI := Z.coaction
  letI := K.coaction
  let w : M Z := RationalComodule.productLift W.coaction N.coaction e s
  let v : M K := w.codRestrict (linearKernel k).carrier (fun x ↦ by
    change linearMap f (e x) - linearMap i (s x) = 0
    exact sub_eq_zero.mpr (he x))
  let r := a ≫ p
  let l := b ≫ q
  have hl : l ≠ 0 := by
    intro hz
    apply ht
    apply Hom.ext
    intro x
    have h : linearMap l (v x) = 0 := by simp [hz]
    change linearMap q (s x) = 0 at h
    exact (hs' x).symm.trans h
  have hls := surjective_to_irreducible hL l hl
  let j := kernelInclusion r
  have hj : j ≫ l = 0 := by
    by_contra hne
    letI := (linearKernel r).asGKModule.coaction
    obtain ⟨v₀, hv₀⟩ := postcompose_surjective hB (rational (j ≫ l))
      (surjective_to_irreducible hL (j ≫ l) hne) t
    have hjap : (j ≫ a) ≫ p = 0 := by
      simpa only [r, j, Category.assoc] using kernelInclusion_comp r
    have hm (x : U) : linearMap (j ≫ a) (v₀ x) ∈ (linearMap d).range := by
      rw [hex₂]
      apply LinearMap.mem_ker.mpr
      simpa only [linearMap_comp, LinearMap.comp_apply, linearMap_zero, LinearMap.zero_apply]
        using LinearMap.congr_fun (congrArg linearMap hjap) (v₀ x)
    obtain ⟨z, hz⟩ := liftCompactMapThroughImage hB d ((rational (j ≫ a)).comp v₀) hm
    have hz₀ := hD z
    apply ht
    apply Hom.ext
    intro x
    have ha : linearMap a (linearMap j (v₀ x)) = 0 := by
      have hh := hz x
      change linearMap d (z x) = linearMap a (linearMap j (v₀ x)) at hh
      rw [hz₀, Hom.zero_apply, map_zero] at hh
      exact hh.symm
    have hb : linearMap b (linearMap j (v₀ x)) = 0 := by
      apply hi
      have heq := LinearMap.congr_fun (congrArg linearMap hab) (linearMap j (v₀ x))
      simpa only [linearMap_comp, LinearMap.comp_apply, ha, map_zero] using heq.symm
    have hv := DFunLike.congr_fun hv₀ x
    change linearMap q (linearMap b (linearMap j (v₀ x))) = t x at hv
    rw [hb, map_zero] at hv
    exact hv.symm
  let e₀ := cokernelProjection j
  let hE := cokernelProjection_isColimit j
  let d₁ := hE.desc (CokernelCofork.ofπ r (kernelInclusion_comp r))
  let d₂ := hE.desc (CokernelCofork.ofπ l hj)
  have hd₁ : e₀ ≫ d₁ = r := hE.fac _ WalkingParallelPair.one
  have hd₂ : e₀ ≫ d₂ = l := hE.fac _ WalkingParallelPair.one
  refine ⟨_, d₁, d₂, LinearMap.ker_eq_bot.mp ?_, ?_⟩
  · rw [eq_bot_iff]
    intro v hv
    obtain ⟨w, rfl⟩ := cokernelProjection_surjective j v
    have hw : linearMap r w = 0 :=
      (LinearMap.congr_fun (congrArg linearMap hd₁) w).symm.trans hv
    rw [Submodule.mem_bot]
    apply LinearMap.mem_ker.mp
    rw [ker_cokernelProjection, range_kernelInclusion]
    exact LinearMap.mem_ker.mpr hw
  · intro v
    obtain ⟨w, hw⟩ := hls v
    exact ⟨linearMap e₀ w, (LinearMap.congr_fun (congrArg linearMap hd₂) w).trans hw⟩


/-- Surjectivity and injectivity on the detecting compact multiplicity
suffice to transfer the irreducible subquotient. -/
theorem _root_.ClassicalFPP.GKModule.IsSubquotient.transfer_of_multiplicity_maps
    (hB : IsLinearlyReductive.{u} B)
    {W Y X L : GKModule.{u} P} (f : W ⟶ Y) (p : W ⟶ X)
    (hf : letI := W.coaction; letI := Y.coaction
      Function.Surjective (postcompose (U := U) (rational f)))
    (hp : letI := W.coaction; letI := X.coaction
      Function.Injective (postcompose (U := U) (rational p)))
    (hL : L.IsIrreducible) (hT : ∃ t : M L, t ≠ 0)
    (hsub : GKModule.IsSubquotient L Y) :
    GKModule.IsSubquotient L X := by
  let D := (linearKernel p).asGKModule
  let C := (linearImage f).quotientGKModule
  letI := D.coaction
  letI := C.coaction
  letI := W.coaction
  letI := Y.coaction
  letI := X.coaction
  let d := kernelInclusion p
  let c := cokernelProjection f
  have hD (s : M D) : s = 0 := by
    let j := rational d
    have hz : postcompose (U := U) (rational p) (j.comp s) = 0 := by
      apply Hom.ext
      intro u
      exact DFunLike.congr_fun (congrArg linearMap (kernelInclusion_comp p)) (s u)
    have h := hp (hz.trans (map_zero (postcompose (U := U) (rational p))).symm)
    apply Hom.ext
    intro u
    apply kernelInclusion_injective p
    have hu := DFunLike.congr_fun h u
    change linearMap d (s u) = 0 at hu
    exact hu.trans (map_zero (linearMap d)).symm
  have hC (s : M C) : s = 0 := by
    obtain ⟨g, hg⟩ := postcompose_surjective hB (rational c) (cokernelProjection_surjective f) s
    obtain ⟨a, ha⟩ := hf g
    apply Hom.ext
    intro u
    have he : linearMap f (a u) = g u := DFunLike.congr_fun ha u
    have hu : linearMap c (g u) = s u := DFunLike.congr_fun hg u
    change s u = 0
    rw [← hu, ← he]
    exact DFunLike.congr_fun (congrArg linearMap (comp_cokernelProjection f)) (a u)
  exact hsub.transfer_of_compactMultiplicity hB f p d c
    (ker_cokernelProjection f).symm (range_kernelInclusion p) hD hC hL hT

end ClassicalFPP.SectionThree
