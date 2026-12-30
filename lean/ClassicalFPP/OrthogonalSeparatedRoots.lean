import ClassicalFPP.OrthogonalSeparation

/-! A separated part of the signed spectrum forces a simple-coroot
inequality to fail, for types B and D. -/
noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups
open Module LieAlgebra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxRecDepth 2600
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP
namespace OrthogonalSpectrum
open SectionSix

variable {I E : Type*} [Fintype I] [DecidableEq I]

section
variable {J M N : Type*} [Finite J] [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] (R : RootPairing J ℂ M N) [R.IsRootSystem]
  (x : M) (e : Basis I ℂ M)
  (he : Set.range R.root = compactRowCoordinateRoots E e)
  {S : Set I} (hs : Separated E (fun i ↦ (e.repr x i).re) S)
include he hs

theorem vanish_on_root (f : Dual ℂ M)
    (hf : ∀ i, f (e i) = axis (fun j ↦ (e.repr x j).re) S i)
    (α : J) (ha : |(R.coroot' α x).re| ≤ 1) : f (R.root α) = 0 := by
  have hshort (hE : Nonempty E) (i : I) (s : Bool) (hα : R.root α = withSign s (e i)) :
      f (R.root α) = 0 := by
    obtain ⟨β,hβ,hv⟩ := signed_short_value R x e he hE i s
    rw [R.root.injective (hα.trans hβ.symm),hv] at ha
    rw [hα]
    have h := hs.single hE i s ha
    cases s <;> simpa [withSign, hf] using h
  have hlong (i j : I) (hne : i ≠ j) (s t : Bool)
      (hα : R.root α = withSign s (e i) - withSign t (e j)) : f (R.root α) = 0 := by
    obtain ⟨β,hβ,hv⟩ := signed_long_value R x e he i j hne s t
    rw [R.root.injective (hα.trans hβ.symm),hv] at ha
    rw [hα,map_sub,sub_eq_zero]
    have h := hs.long hne s t ha
    cases s <;> cases t <;> simpa [withSign, hf] using h
  have hm : R.root α ∈ compactRowCoordinateRoots E e := he ▸ Set.mem_range_self α
  rcases hm.2 with ⟨hE,i,hα | hα⟩ | ⟨i,j,hij,hα | hα | hα⟩
  · exact hshort hE i false hα
  · exact hshort hE i true hα
  · exact hlong i j hij false false hα
  · exact hlong i j hij false true (by simpa [withSign] using hα)
  · exact hlong i j hij true false (by simpa [withSign, sub_eq_add_neg, add_comm] using hα)

end

variable {g : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] (G : PositiveCartan (ℂ ⊗[ℝ] g))
  (e : Basis I ℂ (Dual ℂ G.h)) (he : Set.range G.rootSystem.root = compactRowCoordinateRoots E e)
  (Λ : G.DominantRealParameter) (x : Dual ℂ G.h)
  (hc : G.centralCharacter x = G.centralCharacter Λ.val.val)
include he hc

theorem outside_of_separated {S : Set I}
    (hs : Separated E (fun i ↦ (e.repr x i).re) S) : Λ.OutsideFPP := by
  rw [Λ.outsideFPP_iff]
  intro hin
  let v := fun i ↦ (e.repr x i).re
  let f := e.constr ℂ (axis v S)
  have hf (i : I) : f (e i) = axis v S i := by simp [f]
  have hz := linear_form_vanishes G Λ x hc hin f (vanish_on_root G.rootSystem x e he hs f hf)
  obtain ⟨i,hi⟩ := hs.inhabited
  have h := hf i
  rw [hz,LinearMap.zero_apply,axis,if_pos hi] at h
  split at h <;> norm_num at h

end OrthogonalSpectrum
end ClassicalFPP
