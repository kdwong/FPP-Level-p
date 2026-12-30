import AlgebraicFPP.CartanAutomorphism
import AlgebraicFPP.Symplectic.ChamberAlignment

/-! It suffices to treat the positive chamber for properties of the
normalizer invariant under multiplication by a root reflection. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.PositiveCartan

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  (C : PositiveCartan g)

namespace Normalizer
open InnerConjugacy

local notation "Aut" => g ≃ₗ⁅ℂ⁆ g

theorem by_chambers (P : ∀ f : Aut, C.h.map f.toLieHom = C.h → Prop)
    (hp : ∀ (f : Aut) (hf : C.h.map f.toLieHom = C.h), (∀ β : C.h.root,
      0 < (β.val (f.ofSubalgebras C.h C.h hf C.positiveElement)).re ↔
      0 < (β.val C.positiveElement).re) → P f hf)
    (hs : ∀ (f : Aut) (hf : C.h.map f.toLieHom = C.h) (α : C.h.root) (s : Aut) (h : C.h.map s.toLieHom = C.h),
      FixesCenter s →
      (∀ H : C.h, s H.val = (H - α.val H • IsKilling.coroot α.val : C.h).val) →
      ∀ ht, P (f.trans s) ht → P f hf) :
    ∀ f hf, P f hf := by
  let S : Set C.h := {x | ∃ f hf, ¬ P f hf ∧ f C.positiveElement.val = x.val}
  have roots (x : C.h) (hx : x ∈ S) (β : C.h.root) :
      ∃ α : C.h.root, β.val x = α.val C.positiveElement := by
    obtain ⟨f,hf,_,he⟩ := hx
    obtain ⟨E,hE⟩ := permutes_roots C f hf
    obtain ⟨α,rfl⟩ := E.surjective β
    have hx' : x = f.ofSubalgebras C.h C.h hf C.positiveElement := Subtype.ext he.symm
    exact ⟨α,by rw [hx',hE]⟩
  have finite : ((fun x ↦ (C.rho x).re) '' S).Finite := by
    let A := Finset.univ.filter (fun α : C.h.root ↦ 0 < (α.val C.positiveElement).re)
    let t (σ : C.h.root → C.h.root) : ℝ :=
      ((1 / 2 : ℂ) * ∑ α ∈ A, (σ α).val C.positiveElement).re
    apply (Set.finite_range t).subset
    rintro _ ⟨x,hx,rfl⟩
    choose σ hσ using roots x hx
    refine ⟨σ,?_⟩
    simp only [t,rho,LinearMap.smul_apply,smul_eq_mul,LinearMap.sum_apply]
    exact congrArg (fun z : ℂ ↦ ((1 / 2 : ℂ) * z).re)
      (Finset.sum_congr rfl (fun i _ ↦ (hσ i).symm))
  have step (x : C.h) (hx : x ∈ S) (α : C.h.root) :
      x - α.val x • IsKilling.coroot α.val ∈ S := by
    obtain ⟨f,hf,hn,he⟩ := hx
    obtain ⟨s,h,hz,hr⟩ := InnerConjugacy.reflection C.h α
    have ht : C.h.map (f.trans s).toLieHom = C.h := by
      have hcomp : C.h.map (f.trans s).toLieHom = (C.h.map f.toLieHom).map s.toLieHom := by
        ext z
        rw [LieSubalgebra.mem_map,LieSubalgebra.mem_map]
        constructor
        · rintro ⟨w,hw,rfl⟩
          exact ⟨f w,(LieSubalgebra.mem_map ..).mpr ⟨w,hw,rfl⟩,rfl⟩
        rintro ⟨y,hy,rfl⟩
        obtain ⟨w,hw,rfl⟩ := (LieSubalgebra.mem_map ..).mp hy
        exact ⟨w,hw,rfl⟩
      rw [hcomp,hf,h]
    refine ⟨f.trans s,ht,fun h' ↦ hn (hs f hf α s h hz hr ht h'),?_⟩
    change s (f C.positiveElement.val) = _
    rw [he,hr]
  intro f hf
  by_contra hn
  let T := f.ofSubalgebras C.h C.h hf C.positiveElement
  have hT : T ∈ S := ⟨f,hf,hn,rfl⟩
  have hne : finite.toFinset.Nonempty :=
    ⟨_,finite.mem_toFinset.mpr ⟨T,hT,rfl⟩⟩
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image finite.toFinset id hne
  obtain ⟨x,hx,rfl⟩ := finite.mem_toFinset.mp hm
  have hsimple (α : C.h.root) (ha : α ∈ C.rootBase.support) : 0 < (α.val x).re := by
    have h : (C.rho (x - α.val x • IsKilling.coroot α.val)).re ≤ (C.rho x).re :=
      hmax _ (finite.mem_toFinset.mpr ⟨_,step x hx α,rfl⟩)
    rw [map_sub,map_smul,C.rho_simple α ha,smul_eq_mul,mul_one,Complex.sub_re] at h
    obtain ⟨β,hβ⟩ := roots x hx α
    exact lt_of_le_of_ne (by linarith) (by rw [hβ]; exact (C.regular β).symm)
  have hpos (α : C.h.root) (ha : C.rootBase.IsPos α) : 0 < (α.val x).re := by
    refine ha.induction_on_add (p := fun i ↦ 0 < (i.val x).re) hsimple ?_
    intro j k l he hj hk
    change 0 < (C.rootSystem.root l x).re
    rw [he,LinearMap.add_apply,Complex.add_re]
    exact add_pos hj (hsimple k hk)
  obtain ⟨g',hg,hng,he⟩ := hx
  apply hng
  apply hp
  intro β
  rw [show g'.ofSubalgebras C.h C.h hg C.positiveElement = x from Subtype.ext he,
    ← C.rootBase_isPos_iff]
  refine ⟨fun h ↦ ?_,hpos β⟩
  by_contra hβ
  let _ := C.rootSystem.indexNeg
  have h' := hpos (-β) ((RootPairing.Base.IsPos.neg_iff_not C.rootBase β).mpr hβ)
  change 0 < (C.rootSystem.root (-β) x).re at h'
  rw [show C.rootSystem.root (-β) = -C.rootSystem.root β from
    C.rootSystem.root_eq_neg_iff.mpr rfl,LinearMap.neg_apply,Complex.neg_re,neg_pos] at h'
  exact (not_lt_of_ge h.le) h'

end Normalizer
end ClassicalFPP.PositiveCartan
