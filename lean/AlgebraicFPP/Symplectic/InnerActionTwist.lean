import AlgebraicFPP.Symplectic.PresentedInnerAction
import AlgebraicFPP.Symplectic.SemilinearPairMap

/-! Inner conjugation of the two simultaneous actions. -/

noncomputable section
open WithConv Langlands.RealCoveringGroups ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [R : P.Presentation]

local notation "Pts" => WithConv (A →ₐ[ℂ] ℂ)

namespace Representations
variable (p : WithConv (A →ₐ[ℂ] ℂ)) (X : Representations.{0} P)

def compactTranslation : X.V ≃ₗ[ℂ] X.V :=
  LinearEquiv.ofBijective (atPoint p.ofConv X.coaction)
    ((pointRepresentation X.coaction).apply_bijective p)

theorem compactTranslation_coact (v : X.V) :
    X.coact (compactTranslation p X v) = TensorProduct.congr (compactTranslation p X)
      (innerCoordinateEquiv R.separates (p⁻¹)).toAlgEquiv.toLinearEquiv (X.coact v) := by
  let i := innerCoordinateEquiv R.separates (p⁻¹)
  let E := compactTranslation p X
  have ht (x : X.V ⊗[ℂ] A) :
      TensorProduct.congr E i.toAlgEquiv.toLinearEquiv x =
        TensorProduct.map E.toLinearMap i.toBialgHom.toCoalgHom.toLinearMap x := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y => rw [TensorProduct.congr_tmul,TensorProduct.map_tmul]; rfl
  rw [ht]
  apply tensor_eq_of_separating_functionals
    (fun k : A →ₐ[ℂ] ℂ ↦ k.toLinearMap) R.separates
  intro k
  rw [LinearMap.tensorComponent_map]
  let q : Pts := toConv k
  change atPoint q.ofConv X.coaction (atPoint p.ofConv X.coaction v) =
    atPoint p.ofConv X.coaction
      (atPoint (toConv (q.ofConv.comp i.toAlgEquiv.toAlgHom)).ofConv X.coaction v)
  rw [← atPoint_convMul,← atPoint_convMul,innerCoordinateEquiv_point,inv_inv,
    ← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul]

/-- Postcomposition by a compact element changes the coordinate map
by pullback under conjugation by the inverse element. -/
def AntiIso.translate {X Y : Representations.{0} P}
    {a : A ≃ₛₗ[starRingEnd ℂ] A} {s : g ≃ₛₗ[starRingEnd ℂ] g}
    (L : AntiIso a s X Y) (p : Pts) :
    AntiIso (a.trans (innerCoordinateEquiv R.separates (p⁻¹)).toAlgEquiv.toLinearEquiv)
      (s.trans (R.adjointEquiv p).toLinearEquiv) X Y where
  e := L.e.trans (compactTranslation p Y)
  lie z x := by
    exact (congrArg (compactTranslation p Y) (L.lie z x)).trans
      (Y.atPoint_action p.ofConv (s z) (L.e x))
  compact v := by
    rw [LinearEquiv.trans_apply,compactTranslation_coact,L.compact]
    generalize X.coact v = t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add _ _ ha hb => simp only [map_add,ha,hb]
    | tmul _ _ => simp only [TensorProduct.congr_tmul,LinearEquiv.trans_apply]

def AntiTransport.translate {a : A ≃ₛₗ[starRingEnd ℂ] A}
    {s : g ≃ₛₗ[starRingEnd ℂ] g} (T : AntiTransport.{0} P P a s) (p : Pts) :
    AntiTransport.{0} P P
      (a.trans (innerCoordinateEquiv R.separates (p⁻¹)).toAlgEquiv.toLinearEquiv)
      (s.trans (R.adjointEquiv p).toLinearEquiv) where
  obj := T.obj
  iso X := (T.iso X).translate p
  onto Y := by
    obtain ⟨X,⟨L⟩⟩ := T.onto Y
    exact ⟨X,⟨L.translate p⟩⟩

end Representations
end ClassicalFPP
