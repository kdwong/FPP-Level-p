import SharedGK.Modules.Basic
import ClassicalFPP.PointRepresentation

/-! Relabelling the compact points of both representations preserves the space of rational maps. -/

noncomputable section
set_option autoImplicit false
namespace ClassicalFPP.RationalComodule

variable {B V W W' G : Type} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup W'] [Module ℂ W']

def homEquiv_of_relabel (hB : AlgebraicPointsSeparate B)
    (c : TauCeti.Comodule ℂ B V) (d : TauCeti.Comodule ℂ B W)
    (d' : TauCeti.Comodule ℂ B W')
    (x y : G → B →ₐ[ℂ] ℂ) (hx : Function.Surjective x) (hy : Function.Surjective y)
    (E : V ≃ₗ[ℂ] V) (F : W ≃ₗ[ℂ] W')
    (hE : ∀ g v, E (atPoint (x g) c v) = atPoint (y g) c (E v))
    (hF : ∀ g w, F (atPoint (x g) d w) = atPoint (y g) d' (F w)) :
    letI := c
    letI := d
    letI := d'
    TauCeti.Comodule.Hom ℂ B V W ≃ₗ[ℂ] TauCeti.Comodule.Hom ℂ B V W' := by
  letI := c
  letI := d
  letI := d'
  let e : (V →ₗ[ℂ] W) ≃ₗ[ℂ] (V →ₗ[ℂ] W') := E.arrowCongr F
  have he (f : V →ₗ[ℂ] W) (v : V) : e f (E v) = F (f v) := by
    change F (f (E.symm (E v))) = _
    rw [E.symm_apply_apply]
  have pass (f : V →ₗ[ℂ] W) :
      f.rTensor B ∘ₗ c.coact = d.coact ∘ₗ f ↔
        (e f).rTensor B ∘ₗ c.coact = d'.coact ∘ₗ e f := by
    constructor
    · intro hf
      apply colinear_of_algebraicPoints hB
      intro p v
      obtain ⟨g,rfl⟩ := hy p
      obtain ⟨u,rfl⟩ := E.surjective v
      rw [← hE, he, he, ← hF, atPoint_natural (x g) f hf]
    · intro hf
      apply colinear_of_algebraicPoints hB
      intro p v
      obtain ⟨g,rfl⟩ := hx p
      apply F.injective
      rw [← he, hE, hF, ← he, atPoint_natural (y g) (e f) hf]
  refine
    { toFun := fun f ↦ ⟨e f.toLinearMap, (pass _).mp f.map_coact⟩
      invFun := fun f ↦ ⟨e.symm f.toLinearMap, (pass _).mpr (by
        rw [e.apply_symm_apply]
        exact f.map_coact)⟩
      left_inv := ?_
      right_inv := ?_
      map_add' := ?_
      map_smul' := ?_ }
  · intro f g
    apply DFunLike.ext
    exact fun v ↦ DFunLike.congr_fun (e.map_add f.toLinearMap g.toLinearMap) v
  · intro a f
    apply DFunLike.ext
    exact fun v ↦ DFunLike.congr_fun (e.map_smul a f.toLinearMap) v
  · intro f
    apply DFunLike.ext
    exact fun v ↦ DFunLike.congr_fun (e.symm_apply_apply f.toLinearMap) v
  · intro f
    apply DFunLike.ext
    exact fun v ↦ DFunLike.congr_fun (e.apply_symm_apply f.toLinearMap) v


end ClassicalFPP.RationalComodule
