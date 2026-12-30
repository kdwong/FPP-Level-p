import SharedGK.Modules.Basic
import AlgebraicFPP.AdjointCoverTangent

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 460000
set_option maxRecDepth 2600

namespace ClassicalFPP.ABPTV.Inflation
open RationalComodule

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
    [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
    (P : CartanPair A g) (Q : CartanPair B g)

local notation "Ac" => ℂ ⊗[ℝ] A
local notation "Bc" => ℂ ⊗[ℝ] B
local notation "gc" => ℂ ⊗[ℝ] g

/-- Equality of the three structural maps identifies Cartan pairs
on the same coordinate algebra and Lie algebra. -/
theorem pairs_eq (P' : CartanPair A g) (hθ : P.theta = P'.theta)
    (hi : ∀ T, P.inclusion T = P'.inclusion T)
    (ha : P.adjoint = P'.adjoint) : P = P' := by
  have he := LieHom.ext hi
  cases P
  cases P'
  dsimp only at hθ he ha
  subst_vars
  rfl

/-- The differential and the equality of inflated pairs in Lemma 10.1
follow from the coordinate inclusion, the adjoint action and the common
Cartan involution. -/
theorem of_adjoint (f : A →ₐc[ℝ] B) (hf : Function.Injective f)
    (hθ : Q.theta = P.theta)
    (h : Q.adjoint = corestrictRationalComodule
      (Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ) f).toCoalgHom P.adjoint) :
    ∃ p : Inflation A B, p.pull = f ∧ p.upstairs P = Q := by
  let φ := Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ) f
  let e := LieEquiv.ofBijective (coordinateTangentMap φ) (bijective_of_adjoint P Q φ h hθ)
  let p : Inflation A B := ⟨f,hf,e,fun T ↦ (coordinateTangentMap_functional φ T).symm⟩
  exact ⟨p,rfl,pairs_eq (p.upstairs P) Q hθ.symm
    (fun T ↦ (tangent_of_adjoint P Q φ h T).symm) h.symm⟩

end ClassicalFPP.ABPTV.Inflation
