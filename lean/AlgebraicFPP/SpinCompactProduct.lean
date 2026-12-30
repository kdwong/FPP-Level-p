import AlgebraicFPP.SpinCompactSigns
import AlgebraicFPP.CliffordLineProjection

/-! The two row actions in the minimal parabolic of a genuine spin module. -/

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

variable {n : ℕ}
  {K A M U V : Type} [Group K] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V]

abbrev spinProduct (n c : ℕ) := compactSpin (Fin n) × compactSpin (Fin c)

abbrev largeRow (n c : ℕ) : Representation ℂ (spinProduct n c) (Fin n → ℂ) :=
  vectorRepresentation.comp (MonoidHom.fst _ _)

abbrev smallRow (n c : ℕ) : Representation ℂ (spinProduct n c) (Fin c → ℂ) :=
  vectorRepresentation.comp (MonoidHom.snd _ _)

abbrev firstRow (c : ℕ) (F : CliffordAlgebra (form (Fin n)) →ₐ[ℂ] End ℂ U) (ε : ℂ) :
    Representation ℂ (spinProduct n c) (spinRow F ε) :=
  (compactRow F ε).comp (MonoidHom.fst _ _)

abbrev secondRow (n : ℕ) (G : CliffordAlgebra (form (Fin c)) →ₐ[ℂ] End ℂ V) (δ : ℂ) :
    Representation ℂ (spinProduct n c) (spinRow G δ) :=
  (compactRow G δ).comp (MonoidHom.snd _ _)

def pairedSigns (e : Fin c ↪ Fin n) (s : Signs c) : spinProduct n c :=
  (signLift e s, signLift (Function.Embedding.refl _) s)

/-- Both compact actions on a common group. The second projection
recovers the two Clifford actions. The first projection maps onto the
chosen real compact realization, which may have a central kernel. -/
structure SpinPairMap (n c : ℕ) (K : Type) [Group K] where
  H : Type
  [group : Group H]
  p : H →* K
  q : H →* spinProduct n c
  onto : Function.Surjective p
  lift : (Fin c ↪ Fin n) → Signs c → H
  signs : ∀ e s, q (lift e s) = pairedSigns e s

attribute [instance] SpinPairMap.group

namespace SpinPairMap
variable (Ω : SpinPairMap n c K)

abbrev large : Representation ℂ Ω.H (Fin n → ℂ) := (largeRow n c).comp Ω.q
abbrev small : Representation ℂ Ω.H (Fin c → ℂ) := (smallRow n c).comp Ω.q

abbrev first (F : CliffordAlgebra (form (Fin n)) →ₐ[ℂ] End ℂ U) (ε : ℂ) :
    Representation ℂ Ω.H (spinRow F ε) :=
  (firstRow c F ε).comp Ω.q

abbrev second (G : CliffordAlgebra (form (Fin c)) →ₐ[ℂ] End ℂ V) (δ : ℂ) :
    Representation ℂ Ω.H (spinRow G δ) :=
  (secondRow n G δ).comp Ω.q

theorem tensor_apply (g : Ω.H) :
    Ω.large.tprod Ω.small g =
      ((largeRow n c).tprod (smallRow n c)) (Ω.q g) := rfl

theorem first_signs (F : CliffordAlgebra (form (Fin n)) →ₐ[ℂ] End ℂ U) (ε : ℂ)
    (e : Fin c ↪ Fin n) (s : Signs c) :
    Ω.first F ε (Ω.lift e s) = (preserves_spinRow F e ε).onRow s := by
  change compactRow F ε (Ω.q (Ω.lift e s)).1 = _
  rw [Ω.signs]
  exact compact_sign_action F e ε s

theorem second_signs (G : CliffordAlgebra (form (Fin c)) →ₐ[ℂ] End ℂ V) (δ : ℂ)
    (e : Fin c ↪ Fin n) (s : Signs c) :
    Ω.second G δ (Ω.lift e s) = (preserves_spinRow G (Function.Embedding.refl _) δ).onRow s := by
  change compactRow G δ (Ω.q (Ω.lift e s)).2 = _
  rw [Ω.signs]
  exact compact_sign_action G (Function.Embedding.refl _) δ s

/-- The given product itself may serve as the common group. -/
def of_product (p : spinProduct n c →* K) (hp : Function.Surjective p) : SpinPairMap n c K where
  H := spinProduct n c
  p := p
  q := MonoidHom.id _
  onto := hp
  lift := pairedSigns
  signs _ _ := rfl

end SpinPairMap

variable {α : Representation ℂ K A} {μ : Representation ℂ K M}
    {F : CliffordAlgebra (form (Fin n)) →ₐ[ℂ] End ℂ U}
    {G : CliffordAlgebra (form (Fin c)) →ₐ[ℂ] End ℂ V}
    {ε δ : ℂ}
    {σ : Representation ℂ K
      (spinRow F (-ε) ⊗[ℂ] ((Fin c → ℂ) ⊗[ℂ] spinRow G δ))}

def pairedProjection
    (Ω : SpinPairMap n c K)
    (q : IntertwiningMap (α.comp Ω.p) ((Ω.large).tprod (Ω.small)))
    (r : Representation.Equiv (μ.comp Ω.p) ((Ω.first F ε).tprod (Ω.second G δ)))
    (ht : σ.comp Ω.p = (Ω.first F (-ε)).tprod ((Ω.small).tprod (Ω.second G δ))) :
    SpinRowProjection Ω.p α μ F ε σ where
  onto := Ω.onto
  large := Ω.large
  small := Ω.small
  source := Ω.first F ε
  target := Ω.first F (-ε)
  fixed := Ω.second G δ
  projection := q
  rows := r
  covariance g := compactRow_covariant F ε (Ω.q g).1
  descent := ht

end Axes
end ClassicalFPP.SectionSeven
