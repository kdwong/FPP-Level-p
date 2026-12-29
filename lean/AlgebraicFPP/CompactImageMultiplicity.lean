import SharedGK.Modules.Basic

/-! Compact multiplicities of a comparison image and its quotient. -/
open CategoryTheory
set_option autoImplicit false
namespace ClassicalFPP
universe u v w x
variable {C : Type u} {D : Type w} [Category.{v} C] [Category.{x} D]
  (R : C ⥤ D) (T : D) {G W I Y X : C} (k : G ⟶ W) (a : W ⟶ I)
  (q : G ⟶ Y) (i : Y ⟶ I) (h : q ≫ i = k ≫ a)

include h in
/-- An injective map on multiplicities remains injective on every subobject
when its image is taken as the target. -/
theorem compact_image_injective (hk : Mono (R.map k))
    (ha : Function.Injective (fun j : T ⟶ R.obj W ↦ j ≫ R.map a)) :
    Function.Injective (fun j : T ⟶ R.obj G ↦ j ≫ R.map q) := by
  intro u v huv
  apply (cancel_mono (R.map k)).mp
  apply ha
  have hc (j : T ⟶ R.obj G) :
      (j ≫ R.map k) ≫ R.map a = (j ≫ R.map q) ≫ R.map i := by
    rw [Category.assoc,Category.assoc,← Functor.map_comp,← Functor.map_comp,h]
  exact (hc u).trans ((congrArg (fun s : T ⟶ R.obj Y ↦ s ≫ R.map i) huv).trans (hc v).symm)

include h in
/-- If all the multiplicity maps lift to the source subobject and all of
them occur in its image, the image inclusion is bijective on this type. -/
theorem compact_image_bijective (hi : Mono (R.map i))
    (hk : Function.Surjective (fun j : T ⟶ R.obj G ↦ j ≫ R.map k))
    (ha : Function.Surjective (fun j : T ⟶ R.obj W ↦ j ≫ R.map a)) :
    Function.Bijective (fun j : T ⟶ R.obj Y ↦ j ≫ R.map i) := by
  refine ⟨fun _ _ h' ↦ (cancel_mono (R.map i)).mp h',?_⟩
  intro l
  obtain ⟨j,hj⟩ := ha l
  obtain ⟨r,hr⟩ := hk j
  refine ⟨r ≫ R.map q,?_⟩
  change (r ≫ R.map q) ≫ R.map i = l
  change j ≫ R.map a = l at hj
  change r ≫ R.map k = j at hr
  rw [Category.assoc,← Functor.map_comp,h,Functor.map_comp,← Category.assoc,hr,hj]

include h in
/-- Injectivity persists after a quotient which is injective on the same
multiplicity space. -/
theorem compact_quotient_injective (hk : Mono (R.map k))
    (ha : Function.Injective (fun j : T ⟶ R.obj W ↦ j ≫ R.map a)) (b : Y ⟶ X)
    (hb : Function.Injective (fun j : T ⟶ R.obj Y ↦ j ≫ R.map b)) :
    Function.Injective (fun j : T ⟶ R.obj G ↦ j ≫ R.map (q ≫ b)) := by
  intro u v huv
  apply compact_image_injective R T k a q i h hk ha
  apply hb
  simpa only [Functor.map_comp,Category.assoc] using huv

end ClassicalFPP
