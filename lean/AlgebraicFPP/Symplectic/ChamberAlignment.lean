import AlgebraicFPP.Symplectic.CartanImages
import AlgebraicFPP.Symplectic.Reflection

/-! Conjugacy of positive Cartans preserving infinitesimal characters. -/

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

theorem images_reflection {x : J.h} (hx : x ∈ C.images J) (α : J.h.root) :
    x - α.val x • IsKilling.coroot α.val ∈ C.images J := by
  obtain ⟨f,hf,hz,he⟩ := hx
  obtain ⟨s,hs,hc,hr⟩ := InnerConjugacy.reflection J.h α
  refine ⟨f.trans s, ?_, hz.trans hc, ?_⟩
  · have hcomp : C.h.map (f.trans s).toLieHom =
        (C.h.map f.toLieHom).map s.toLieHom := by
      ext z
      rw [LieSubalgebra.mem_map, LieSubalgebra.mem_map]
      constructor
      · rintro ⟨w,hw,rfl⟩
        exact ⟨f w,(LieSubalgebra.mem_map ..).mpr ⟨w,hw,rfl⟩,rfl⟩
      · rintro ⟨y,hy,rfl⟩
        obtain ⟨w,hw,rfl⟩ := (LieSubalgebra.mem_map ..).mp hy
        exact ⟨w,hw,rfl⟩
    rw [hcomp,hf,hs]
  · change s (f C.positiveElement.val) = _
    rw [he,hr]

/-- A maximum of the real part of ρ lies in the prescribed open chamber.
Reflecting across a simple wall on the wrong side would increase the value. -/
theorem images_positive {x : J.h} (hx : x ∈ C.images J)
    (hm : ∀ y ∈ C.images J, (J.rho y).re ≤ (J.rho x).re) (β : J.h.root) :
    0 < (β.val x).re ↔ 0 < (β.val J.positiveElement).re := by
  have hs (α : J.h.root) (ha : α ∈ J.rootBase.support) : 0 < (α.val x).re := by
    have h := hm _ (C.images_reflection J hx α)
    rw [map_sub, map_smul, J.rho_simple α ha, smul_eq_mul, mul_one, Complex.sub_re] at h
    exact lt_of_le_of_ne (by linarith) (C.images_regular J hx α).symm
  have hp (α : J.h.root) (hα : J.rootBase.IsPos α) : 0 < (α.val x).re := by
    refine hα.induction_on_add (p := fun i ↦ 0 < (i.val x).re) hs ?_
    intro j k l he hj hk
    change 0 < (J.rootSystem.root l x).re
    rw [he,LinearMap.add_apply,Complex.add_re]
    exact add_pos hj (hs k hk)
  rw [← J.rootBase_isPos_iff]
  refine ⟨fun h ↦ ?_, hp β⟩
  by_contra hn
  let _ := J.rootSystem.indexNeg
  have he := hp (-β) ((RootPairing.Base.IsPos.neg_iff_not J.rootBase β).mpr hn)
  change 0 < (J.rootSystem.root (-β) x).re at he
  rw [show J.rootSystem.root (-β) = -J.rootSystem.root β from
    J.rootSystem.root_eq_neg_iff.mpr rfl,LinearMap.neg_apply,Complex.neg_re,neg_pos] at he
  exact (not_lt_of_ge h.le) he

/-- Any two choices of positive Cartan for the same complex Lie algebra
are conjugate by an automorphism acting trivially on its enveloping center. -/
theorem chamber_conjugacy : Nonempty (ChamberConjugacy C J) := by
  obtain ⟨x,hx,hm⟩ := C.images_max J
  have hp := C.images_positive J hx hm
  obtain ⟨f,hf,hz,he⟩ := hx
  refine ⟨⟨f,hf,?_,hz⟩⟩
  have he' : f.ofSubalgebras C.h J.h hf C.positiveElement = x := Subtype.ext he
  rw [he']
  exact hp

end ClassicalFPP.PositiveCartan
