import AlgebraicFPP.Symplectic.RegularCartan
import AlgebraicFPP.ChamberConjugacy
import ClassicalFPP.DominantCharacter

/-! Transport of regular elements and maximization of the positive half-sum. -/

noncomputable section
open LieAlgebra LieModule
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 2500

namespace ClassicalFPP.PositiveCartan
open InnerConjugacy

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  (C J : PositiveCartan g)

/-- Images in the second Cartan of the chosen element of the first Cartan,
under Lie automorphisms preserving the enveloping center. -/
def images : Set J.h :=
  {x | ∃ f : g ≃ₗ⁅ℂ⁆ g, C.h.map f.toLieHom = J.h ∧ FixesCenter f ∧
    f C.positiveElement.val = x.val}

theorem images_nonempty : (C.images J).Nonempty := by
  have h (D : PositiveCartan g) (α : D.h.root) : α.val D.positiveElement ≠ 0 :=
    fun e ↦ D.regular α (by rw [e]; rfl)
  obtain ⟨f,hf,hz⟩ := cartan_conjugacy C.h J.h C.positiveElement (h C) J.positiveElement (h J)
  exact ⟨f.ofSubalgebras C.h J.h hf C.positiveElement,f,hf,hz,rfl⟩

theorem images_roots {x : J.h} (hx : x ∈ C.images J) (β : J.h.root) :
    ∃ α : C.h.root, β.val x = α.val C.positiveElement := by
  obtain ⟨f,hf,_,he⟩ := hx
  obtain ⟨E,_,hsp,_⟩ := Langlands.RootData.exists_rootPairingEquiv_of_lieEquiv
    C.h J.h f hf
  obtain ⟨α,rfl⟩ := E.indexEquiv.surjective β
  obtain ⟨X,hX,hne⟩ := α.val.exists_ne_zero
  have hy : f X ≠ 0 := fun h ↦ hne (f.injective (h.trans f.map_zero.symm))
  have hs := IsKilling.lie_eq_smul_of_mem_rootSpace hX C.positiveElement
  have ht := IsKilling.lie_eq_smul_of_mem_rootSpace ((hsp α X).mpr hX) x
  refine ⟨α,smul_left_injective ℂ hy ?_⟩
  change ⁅x.val,f X⁆ = _ at ht
  rw [← he] at ht
  exact ht.symm.trans (((f.map_lie _ _).symm.trans (congrArg f hs)).trans (f.map_smul _ _))

theorem images_regular {x : J.h} (hx : x ∈ C.images J) (β : J.h.root) :
    (β.val x).re ≠ 0 := by
  obtain ⟨α,h⟩ := C.images_roots J hx β
  rw [h]
  exact C.regular α

/-- There are only finitely many values of the half-sum on these images,
since each individual root takes its values among those of the original
root system. -/
theorem images_max :
    ∃ x ∈ C.images J, ∀ y ∈ C.images J, (J.rho y).re ≤ (J.rho x).re := by
  let A := Finset.univ.filter (fun α : J.h.root ↦ 0 < (α.val J.positiveElement).re)
  let s (σ : J.h.root → C.h.root) : ℝ :=
    ((1 / 2 : ℂ) * ∑ α ∈ A, (σ α).val C.positiveElement).re
  let S := (fun x ↦ (J.rho x).re) '' C.images J
  have hS : S.Finite := by
    apply (Set.finite_range s).subset
    rintro _ ⟨x,hx,rfl⟩
    choose σ hσ using C.images_roots J hx
    refine ⟨σ,?_⟩
    simp only [s,rho,LinearMap.smul_apply,smul_eq_mul,LinearMap.sum_apply]
    exact congrArg (fun z : ℂ ↦ ((1 / 2 : ℂ) * z).re)
      (Finset.sum_congr rfl (fun i _ ↦ (hσ i).symm))
  have hn : hS.toFinset.Nonempty := by
    obtain ⟨x,hx⟩ := C.images_nonempty J
    exact ⟨_,hS.mem_toFinset.mpr ⟨x,hx,rfl⟩⟩
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image hS.toFinset id hn
  obtain ⟨x,hx,rfl⟩ := hS.mem_toFinset.mp hm
  exact ⟨x,hx,fun y hy ↦ hmax _ (hS.mem_toFinset.mpr ⟨y,hy,rfl⟩)⟩

theorem rho_simple (α : J.h.root) (ha : α ∈ J.rootBase.support) :
    J.rho (IsKilling.coroot α.val) = 1 := by
  have hf : Finset.univ.filter J.rootBase.IsPos = Finset.univ.filter
      (fun a : J.h.root ↦ 0 < (a.val J.positiveElement).re) :=
    Finset.filter_congr fun a _ ↦ J.rootBase_isPos_iff a
  have h := simple_coroot_complex_halfSum J.rootSystem J.rootBase α ha
  rw [hf] at h
  exact h

end ClassicalFPP.PositiveCartan
