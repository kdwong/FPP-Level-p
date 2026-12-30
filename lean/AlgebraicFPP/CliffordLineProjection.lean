import AlgebraicFPP.CliffordVectorAction
import ClassicalFPP.SectionSevenLineContraction

/-! The map on the noncompact tensor in Lemma 7.1. On the first
row take Clifford multiplication. On the other row take the identity. -/

noncomputable section
open scoped Classical TensorProduct
open Module
set_option autoImplicit false
set_option maxHeartbeats 540000

namespace ClassicalFPP.SectionSeven

variable {c d : ℕ} {X Y W : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup W] [Module ℂ W]

open SpinClifford Representation
namespace Axes

variable {H K A M X₀ Y₀ : Type} [Group H] [Group K]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    [AddCommGroup X₀] [Module ℂ X₀] [AddCommGroup Y₀] [Module ℂ Y₀]
    {α : Representation ℂ K A} {μ : Representation ℂ K M}
    {p : H →* K} {n : ℕ}
    {F : CliffordAlgebra (form (Fin n)) →ₐ[ℂ] End ℂ X₀}
    {ε : ℂ}
    {σ : Representation ℂ K (spinRow F (-ε) ⊗[ℂ] ((Fin c → ℂ) ⊗[ℂ] Y₀))}

/-- The two row actions are taken on a common covering group. -/
structure SpinRowProjection (p : H →* K)
    (α : Representation ℂ K A) (μ : Representation ℂ K M)
    (F : CliffordAlgebra (form (Fin n)) →ₐ[ℂ] End ℂ X₀) (ε : ℂ)
    (σ : Representation ℂ K (spinRow F (-ε) ⊗[ℂ] ((Fin c → ℂ) ⊗[ℂ] Y₀))) where
  onto : Function.Surjective p
  large : Representation ℂ H (Fin n → ℂ)
  small : Representation ℂ H (Fin c → ℂ)
  source : Representation ℂ H (spinRow F ε)
  target : Representation ℂ H (spinRow F (-ε))
  fixed : Representation ℂ H Y₀
  projection : IntertwiningMap (α.comp p) (large.tprod small)
  rows : Representation.Equiv (μ.comp p) (source.tprod fixed)
  covariance : ∀ g v x, multiplication F (large g v) (source g x).val =
    (target g (spinMul F ε v x)).val
  descent : σ.comp p = target.tprod (small.tprod fixed)

namespace SpinRowProjection

variable (R : SpinRowProjection p α μ F ε σ)

def contraction :
    Contraction p α μ σ (Fin n → ℂ) (Fin c → ℂ) (spinRow F ε) Y₀ where
  surjective := R.onto
  left := R.large
  right := R.small
  first := R.source
  second := R.fixed
  firstTarget := R.target
  secondTarget := R.small.tprod R.fixed
  projection := R.projection
  rows := R.rows
  contract := spinIntertwiner F ε R.large R.source R.target R.covariance
  contract' := ⟨LinearMap.id, fun _ ↦ rfl⟩
  target := R.descent

/-- The moving differential has coefficient one on each paired axis. -/
def paired (e : Fin c ↪ Fin n) (I : Finset (Fin c)) (z : A)
    (hz : R.projection z =
      ∑ i ∈ I, Pi.basisFun ℂ (Fin n) (e i) ⊗ₜ[ℂ] Pi.basisFun ℂ (Fin c) i) :
    LineContraction R.contraction I z where
  axis i := Pi.basisFun ℂ (Fin n) (e i)
  weight := hz
  clifford i := spinAxisEquiv F ε (e i)
  first _ _ := rfl
  second _ := rfl

end SpinRowProjection
end Axes
end ClassicalFPP.SectionSeven
