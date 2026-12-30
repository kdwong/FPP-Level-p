import ClassicalFPP.SectionFourTrivialPrescribedDeformationData
import ClassicalFPP.SectionThreeAlgebraicTemperedSelection
import ClassicalFPP.AlgebraicKnappSteinChain

/-! Identification of a prescribed irreducible quotient with the image
of a product of intertwiners. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false

namespace ClassicalFPP.Representations
variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation] {X Y W : Representations.{0} P}

/-- A nonzero morphism killing the kernel of a simple quotient has exactly
that kernel. In particular the map to its image is the specified quotient
up to the unique isomorphism respecting the maps from X. -/
theorem image_iso_of_quotient (q : X ⟶ Y) (hq : Function.Surjective (linearMap q))
    (hY : Y.IsIrreducible) (a : X ⟶ W) (ha : a ≠ 0)
    (hk : (linearMap q).ker ≤ (linearMap a).ker) :
    ∃ e : intertwinerImage a ≅ Y, intertwinerToImage a ≫ e.hom = q := by
  apply exists_quotientIso_of_ker_eq _ _ (intertwinerToImage_surjective _) hq
  rw [ker_intertwinerToImage]
  apply le_antisymm _ hk
  let _ := X.coaction
  let _ := Y.coaction
  let S := stableKernel (morphism_intertwines a)
  let _ := S.asGK.coaction
  let i : S.asGK ⟶ X := ofMap _ S.inclusion_intertwines
  have he : i ≫ q = 0 := by
    by_contra hn
    have hs := surjective_of_nonzero_of_irreducible _ hY hn
    apply ha
    apply hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨z, hz⟩ := hs (linearMap q x)
    have hz' : linearMap q (linearMap i z) = linearMap q x := hz
    have h₀ : linearMap a (linearMap i z) = 0 := z.property
    have h₁ : linearMap a (x - linearMap i z) = 0 := hk (show x - linearMap i z ∈ (linearMap q).ker by
      rw [LinearMap.mem_ker, map_sub, hz', sub_self])
    rw [map_sub, h₀, sub_zero] at h₁
    exact h₁
  intro x hx
  exact LinearMap.congr_fun (congrArg linearMap he) (⟨x,hx⟩ : S.asGK.V)

theorem irreducible_pullback_iso (e : X ≅ Y) (h : Y.IsIrreducible) : X.IsIrreducible := by
  let _ := X.coaction
  let _ := Y.coaction
  let f := toComoduleHom (morphism_intertwines e.hom)
  let r := toComoduleHom (morphism_intertwines e.inv)
  have hf : Function.LeftInverse r f := fun v ↦
    LinearMap.congr_fun (congrArg linearMap e.hom_inv_id) v
  have hr : Function.LeftInverse f r := fun v ↦
    LinearMap.congr_fun (congrArg linearMap e.inv_hom_id) v
  let _ := h.1
  refine ⟨hr.injective.nontrivial, fun S hS ↦ ?_⟩
  have hs : ∀ Z v, v ∈ S.map f → Y.action Z v ∈ S.map f := by
    intro Z v hv
    obtain ⟨w, hw, rfl⟩ := TauCeti.Subcomodule.mem_map.mp hv
    exact TauCeti.Subcomodule.mem_map.mpr ⟨X.action Z w, hS Z w hw, (morphism_intertwines e.hom).1 Z w⟩
  rcases h.2 (S.map f) hs with hb | ht
  · left
    apply bot_unique
    intro x hx
    have hy : f x ∈ S.map f := TauCeti.Subcomodule.mem_map.mpr ⟨x, hx, rfl⟩
    rw [hb, TauCeti.Subcomodule.mem_bot] at hy
    exact TauCeti.Subcomodule.mem_bot.mpr (hf.injective (hy.trans (map_zero _).symm))
  · right
    apply top_unique
    intro x _
    have hy : f x ∈ S.map f := ht.symm ▸ TauCeti.Subcomodule.mem_top _
    obtain ⟨w, hw, he⟩ := TauCeti.Subcomodule.mem_map.mp hy
    exact hf.injective he ▸ hw

end ClassicalFPP.Representations

namespace ClassicalFPP.SectionFour
open Representations AlgebraicKnappSteinFamily
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {r n : ℕ}
local notation "P" => originalSymplecticCartanPair (r + 1)
local notation "Ray" => Set.Ici (0 : ℝ)

/-- Along the given ray the nonzero long product is identified with the
prescribed quotient by a single kernel inclusion at each parameter. -/
def trivialLineDeformation_of_factors
    (Y : Ray → Option (Fin (n + 1)) → Representations.{0} (P).pairCoordinates)
    (B : ∀ v, Y v none ⟶ Y v (some 0))
    (C : ∀ v, ∀ i : Fin n, Y v (some i.castSucc) ⟶ Y v (some i.succ))
    (first : ∀ F : AlgebraicKnappSteinFamily Y, (∀ v, F.regular v none (some 0)) → Prop)
    (hfirst : first (ofChain Y B C) (fun _ ↦ trivial))
    (δ : CompactType (compactSymplecticCoordinateAlgebra (r + 1)))
    (Q : Ray → Representations.{0} (P).pairCoordinates)
    (hQ : ∀ v, (Q v).IsIrreducible) (hδ : ∀ v, δ.Occurs (Q v).coaction)
    (q : ∀ v, Y v none ⟶ Q v) (hq : ∀ v, Function.Surjective (linearMap (q v)))
    (hn : ∀ v, initialProduct Y B C v (Fin.last n) ≠ 0)
    (hk : ∀ v, (linearMap (q v)).ker ≤ (linearMap (initialProduct Y B C v (Fin.last n))).ker) :
    TrivialLineDeformationData (r := r) n Y first δ Q where
  family := ofChain Y B C
  frontRegular _ := trivial
  longRegular _ := trivial
  adjacentRegular _ _ _ h := h
  intermediate := hfirst
  quotient := q
  quotientSurjective := hq
  longImage v := by
    let a := initialProduct Y B C v (Fin.last n)
    obtain ⟨e, _⟩ := image_iso_of_quotient (q v) (hq v) (hQ v) a (hn v) (hk v)
    refine ⟨irreducible_pullback_iso e (hQ v), ?_⟩
    let _ := (intertwinerImage a).coaction
    let _ := (Q v).coaction
    let f := toComoduleHom (morphism_intertwines e.hom)
    let j := toComoduleHom (morphism_intertwines e.inv)
    have hf : Function.LeftInverse j f := fun x ↦
      LinearMap.congr_fun (congrArg linearMap e.hom_inv_id) x
    have hj : Function.LeftInverse f j := fun x ↦
      LinearMap.congr_fun (congrArg linearMap e.inv_hom_id) x
    exact (compactType_occurs_iff_of_bijectiveRationalHom (intertwinerImage a).coaction (Q v).coaction f
      ⟨hf.injective, hj.surjective⟩ δ).mpr (hδ v)

end ClassicalFPP.SectionFour
