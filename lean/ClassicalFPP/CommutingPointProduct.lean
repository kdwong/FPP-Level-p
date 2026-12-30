import ClassicalFPP.RationalPointHomBialgebra
import ClassicalFPP.CoordinateConjugation
import SharedGK.RationalRepresentations.Points

/-! Products of commuting algebraic homomorphisms. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

variable {A : Type} [CommRing A] [HopfAlgebra ℂ A]
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (f g : A →ₐc[ℂ] B)
local notation "p₀" => pointPullback (F := ℂ) f
local notation "q₀" => pointPullback (F := ℂ) g

/-- Two homomorphisms with commuting images can be multiplied. -/
def commutingProduct (hB : AlgebraicPointsSeparate B)
    (h : ∀ p q, Commute ((p₀) p) ((q₀) q)) : A →ₐc[ℂ] B := by
  let t : WithConv (B →ₐ[ℂ] ℂ) →* WithConv (A →ₐ[ℂ] ℂ) :=
    { toFun := fun p ↦ (p₀) p * (q₀) p
      map_one' := by rw [map_one,map_one,one_mul]
      map_mul' := fun p q ↦ by
        rw [map_mul,map_mul,mul_assoc,← mul_assoc ((p₀) q), (h q p).eq,
          mul_assoc,mul_assoc] }
  exact bialgHomOfPointHom hB (toConv f.toAlgHom * toConv g.toAlgHom).ofConv t
    (fun p ↦ (AlgHom.comp_convMul_distrib p.ofConv (toConv f.toAlgHom) (toConv g.toAlgHom)).symm)

variable (hB : AlgebraicPointsSeparate B)
  (h : ∀ p q : WithConv (B →ₐ[ℂ] ℂ),
    Commute (pointPullback (F := ℂ) f p) (pointPullback (F := ℂ) g q))

theorem commutingProduct_apply (a : A) :
    commutingProduct f g hB h a =
      Algebra.TensorProduct.lift f.toAlgHom g.toAlgHom (fun _ _ ↦ Commute.all ..)
        (Coalgebra.comul a) :=
  AlgHom.convMul_apply (toConv f.toAlgHom) (toConv g.toAlgHom) a

theorem commutingProduct_point (p : WithConv (B →ₐ[ℂ] ℂ)) :
    pointPullback (F := ℂ) (commutingProduct f g hB h) p = (p₀) p * (q₀) p :=
  WithConv.ext (AlgHom.comp_convMul_distrib p.ofConv (toConv f.toAlgHom) (toConv g.toAlgHom))

theorem commutingProduct_conjugation
    (γ : CoordinateConjugation A) (δ : CoordinateConjugation B)
    (hf : ∀ x, f (γ.equiv x) = δ.equiv (f x))
    (hg : ∀ x, g (γ.equiv x) = δ.equiv (g x)) (x : A) :
    commutingProduct f g hB h (γ.equiv x) = δ.equiv (commutingProduct f g hB h x) := by
  rw [commutingProduct_apply,commutingProduct_apply,γ.comul]
  generalize Coalgebra.comul (R := ℂ) x = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul a b =>
    rw [TensorProduct.congr_tmul,Algebra.TensorProduct.lift_tmul,
      Algebra.TensorProduct.lift_tmul,δ.map_mul]
    exact congrArg₂ (· * ·) (hf a) (hg b)

end ClassicalFPP.CompactFactor
