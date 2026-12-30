import SharedGK.Modules.Basic
import AlgebraicFPP.SpinInfinitesimalAgreement
import AlgebraicFPP.ContinuousProductCoefficients

/-! A single group on which both half-spin rows, the smaller defining
representation and the tensor of the two defining representations agree
with the prescribed compact actions. -/

noncomputable section
open Module Representation CliffordAlgebra Langlands.RealCoveringGroups
  Langlands.ClassicalAndExceptionalGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.Axes
open SpinClifford
variable {n c : ℕ}

open CompactFactor RationalComodule Langlands.LinearAlgebraicGroups
variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
  (K : ABPTV.CompactRealization A)
  (D : SpinPlanes n c → AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))

open Variation

variable {V W U Y : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Y] [Module ℂ Y]

def DualPlaneType (a : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) V)
    (σ : Representation ℂ (spinProduct n c) W) : Prop :=
  ∃ f : W ≃ₗ[ℂ] Dual ℂ V, ∀ i w,
    Derivative (fun t ↦ f (σ (spinRotation i t) w))
      ((-(infinitesimal a (D i)).dualMap) (f w))

theorem DualPlaneType.lift [FiniteDimensional ℂ V]
    {D : SpinPlanes n c → AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)}
    {a : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) V} {σ : Representation ℂ (spinProduct n c) W}
    (h : DualPlaneType D a σ) (hc : ContinuousCoefficients σ) :
    ∃ L : Subgroup (K.K × spinProduct n c), ContainsCompactRotations K D L ∧
      ∀ Ω : SpinPairMap n c K.K, (∀ g, (Ω.p g,Ω.q g) ∈ L) →
        Nonempty (Representation.Equiv
          ((Representation.dual ((pointRepresentation a).comp K.complexPoints)).comp Ω.p) (σ.comp Ω.q)) := by
  obtain ⟨f,hf⟩ := h
  refine ⟨_,spinAgreement_of_dual_derivative K D a σ f.toLinearMap hc hf,fun Ω hΩ ↦ ?_⟩
  refine ⟨(Representation.Equiv.mk (ρ := σ.comp Ω.q)
    (σ := (Representation.dual ((pointRepresentation a).comp K.complexPoints)).comp Ω.p) f ?_).symm⟩
  exact fun g ↦ LinearMap.ext (fun w ↦ hΩ g w)

theorem continuous_smallRow (n c : ℕ) : ContinuousCoefficients (smallRow n c) :=
  (continuous_vector_row c).on_right (compactSpin (Fin n))

theorem continuous_largeRow (n c : ℕ) : ContinuousCoefficients (largeRow n c) :=
  (continuous_vector_row n).on_left (compactSpin (Fin c))

theorem continuous_spin_rows [FiniteDimensional ℂ U]
    (F : CliffordAlgebra (form (Fin n)) →ₐ[ℂ] End ℂ U)
    (G : CliffordAlgebra (form (Fin c)) →ₐ[ℂ] End ℂ Y) (ε δ : ℂ) :
    ContinuousCoefficients ((firstRow c F ε).tprod (secondRow n G δ)) :=
  (continuous_spin_row F ε).exterior (continuous_spin_row G δ)

variable {T R : Type} [AddCommGroup T] [Module ℂ T] [AddCommGroup R] [Module ℂ R]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  [FiniteDimensional ℂ T] [FiniteDimensional ℂ R] [FiniteDimensional ℂ U]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))]

theorem simultaneous_spin_rows
    (hc : ∀ x : ℂ ⊗[ℝ] A, x*x = x → x = 0 ∨ x = 1)
    (hs : Submodule.span ℂ (Set.range D) = ⊤)
    (hr : ∀ i, (CoordinateConjugation.complexification A).tangent (D i) = D i)
    {F : CliffordAlgebra (form (Fin n)) →ₐ[ℂ] End ℂ U}
    {G : CliffordAlgebra (form (Fin c)) →ₐ[ℂ] End ℂ Y} {ε δ : ℂ}
    {a : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) V} {b : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) W}
    {l : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) T} (π : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) R)
    (ha : DualPlaneType D a ((firstRow c F ε).tprod (secondRow n G δ)))
    (hb : DualPlaneType D b ((firstRow c F (-ε)).tprod (secondRow n G δ)))
    (hl : DualPlaneType D l (smallRow n c))
    (J : ((Fin n → ℂ) ⊗[ℂ] (Fin c → ℂ)) →ₗ[ℂ] R)
    (hJ : ∀ i w, Derivative (fun t ↦ J (((largeRow n c).tprod (smallRow n c))
      (spinRotation i t) w)) (infinitesimal π (D i) (J w))) :
    ∃ Ω : SpinPairMap n c K.K,
      Nonempty (Representation.Equiv ((Representation.dual ((pointRepresentation a).comp K.complexPoints)).comp Ω.p)
        ((Ω.first F ε).tprod (Ω.second G δ))) ∧
      Nonempty (Representation.Equiv ((Representation.dual ((pointRepresentation b).comp K.complexPoints)).comp Ω.p)
        ((Ω.first F (-ε)).tprod (Ω.second G δ))) ∧
      Nonempty (Representation.Equiv ((Representation.dual ((pointRepresentation l).comp K.complexPoints)).comp Ω.p)
        Ω.small) ∧
      ∃ j : IntertwiningMap (Ω.large.tprod Ω.small)
        (((pointRepresentation π).comp K.complexPoints).comp Ω.p), ∀ v, j v = J v := by
  obtain ⟨La,ha₁,ha₂⟩ := ha.lift K (continuous_spin_rows F G ε δ)
  obtain ⟨Lb,hb₁,hb₂⟩ := hb.lift K (continuous_spin_rows F G (-ε) δ)
  obtain ⟨Ll,hl₁,hl₂⟩ := hl.lift K (continuous_smallRow n c)
  have hj := spinAgreement_of_derivative K D π _ J
    ((continuous_largeRow n c).tensor (continuous_smallRow n c)) hJ
  obtain ⟨Ω,hΩ⟩ := (ha₁.inf (hb₁.inf (hl₁.inf hj))).cover hc hs hr
  refine ⟨Ω,ha₂ Ω (fun g ↦ (hΩ g).1),hb₂ Ω (fun g ↦ (hΩ g).2.1),
    hl₂ Ω (fun g ↦ (hΩ g).2.2.1),⟨J,?_⟩,fun _ ↦ rfl⟩
  exact fun g ↦ LinearMap.ext (fun v ↦ (hΩ g).2.2.2 v)

end ClassicalFPP.SectionSeven.Axes
