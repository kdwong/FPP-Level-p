import ClassicalFPP.PairRationalTensor
import ClassicalFPP.RationalPoints

noncomputable section

open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

/-- If a compact point acts by a scalar on each tensor factor, it acts
by their product on the ordered tensor of the factors. -/
theorem tensorFold_scalar
    {C g J' : Type} [CommRing C] [HopfAlgebra ℂ C] [LieRing g] [LieAlgebra ℂ g]
    {Q : GKCoordinates C g} [Q.Presentation] (p : C →ₐ[ℂ] ℂ)
    (L : List J') (F : J' → Representations Q) (Z : Representations Q)
    (c : J' → ℂ) (s : ℂ)
    (factors : List (Representations Q)) (hfactors : factors = L.map F)
    (hL : ∀ j ∈ L, ∀ v : (F j).V, atPoint p (F j).coaction v = c j • v)
    (hZ : ∀ v : Z.V, atPoint p Z.coaction v = s • v) :
    let Y := factors.foldr Representations.rationalTensorProduct Z
    ∀ v : Y.V, atPoint p Y.coaction v = ((L.map c).prod * s) • v := by
  subst factors
  induction L with
  | nil =>
    change ∀ v : Z.V, atPoint p Z.coaction v = ((1 : ℂ) * s) • v
    rw [one_mul]
    exact hZ
  | cons i L ih =>
    dsimp only [List.map_cons,List.foldr_cons,List.prod_cons]
    let Y := (L.map F).foldr Representations.rationalTensorProduct Z
    have hy := ih (fun t ht ↦ hL t (List.mem_cons_of_mem i ht))
    suffices h : atPoint p ((F i).rationalTensorProduct Y).coaction =
        ((c i * (L.map c).prod) * s) • LinearMap.id by
      exact LinearMap.congr_fun h
    rw [Representations.rationalTensorProduct_coaction]
    apply TensorProduct.ext'
    intro v w
    calc
      _ = atPoint p (F i).coaction v ⊗ₜ[ℂ] atPoint p Y.coaction w :=
        atPoint_tensor p (F i).coaction Y.coaction v w
      _ = _ := by
        rw [hL i List.mem_cons_self, hy]
        change ((c i • v) ⊗ₜ[ℂ] (((L.map c).prod * s) • w)) =
          ((c i * (L.map c).prod) * s) • (v ⊗ₜ[ℂ] w)
        simpa only [mul_assoc] using
          TensorProduct.smul_tmul_smul (R := ℂ) (c i) ((L.map c).prod * s) v w

end ClassicalFPP.SectionFour
